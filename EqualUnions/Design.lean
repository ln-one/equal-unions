import EqualUnions.Dense
import EqualUnions.Upper
import EqualUnions.Growth

/-!
# Two constructions for avoiding prescribed collisions

The first uses disjoint tests on consecutive labels. The second reduces
all m-way splits to only the pairs made of one side of size u and the union
of the others. The challenges are explicit lists with checked lengths.
-/

namespace EqualUnions.Design

open EqualUnions.Resolve EqualUnions.Counting EqualUnions.Repair
open Classical
noncomputable section

variable {X R : Type}

/-! ## Dense construction -/

private theorem covering_size (T : List X) (blocks : List (List X))
    (distinct : blocks.flatten.Nodup)
    (all : ∀ b ∈ blocks, ∃ x ∈ b, x ∈ T) : blocks.length ≤ T.length := by
  let keep := fun x => decide (x ∈ T)
  have lower : blocks.length ≤ (blocks.flatten.filter keep).length := by
    clear distinct
    induction blocks with
    | nil => simp
    | cons b bs ih =>
      obtain ⟨x, hx, inT⟩ := all b (by simp)
      have positive : 0 < (b.filter keep).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, decide_eq_true inT⟩)
      have smaller := ih (fun c hc => all c (List.mem_cons_of_mem _ hc))
      rw [List.flatten_cons, List.filter_append, List.length_append, List.length_cons]
      omega
  apply Nat.le_trans lower
  exact Static.subsetLength (List.Sublist.nodup List.filter_sublist distinct)
    (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)

private def batch (labels : List X) (width i : Nat) : List X :=
  (labels.drop (i*width)).take width

private theorem untested (labels : List X) (width q : Nat) (x : X)
    (mem : x ∈ labels) (miss : ∀ i < q, x ∉ batch labels width i) :
    x ∈ labels.drop (q*width) := by
  induction q with
  | zero => simpa using mem
  | succ q ih =>
    have prev := ih (fun i hi => miss i (by omega))
    have old : x ∈ batch labels width q ++ (labels.drop (q*width)).drop width := by
      unfold batch
      rw [List.take_append_drop]
      exact prev
    have tail := (List.mem_append.mp old).resolve_left (miss q (by omega))
    rwa [List.drop_drop, ← Nat.succ_mul] at tail

/-- D = floor((n-k)/(m-1))+1 consecutive tests, each of size at most m-1.
A collision would force all k labels into the untested suffix. -/
theorem grouped (labels : List X) (sizes : List Nat)
    (allX : ∀ x, x ∈ labels) (arity : 2 ≤ sizes.length) (positive : 0 < sizes.sum)
    (fits : sizes.sum ≤ labels.length) :
    ∃ H : Replay.Table (Fin ((labels.length - sizes.sum)/(sizes.length-1)+1)) X,
      Avoids H sizes := by
  let d := sizes.length - 1
  let q := (labels.length - sizes.sum) / d + 1
  let H : Replay.Table (Fin q) X := fun i x => decide (x ∈ batch labels d i.val)
  refine ⟨H, ?_⟩
  rintro ⟨blocks, lengths, nd, W, agree⟩
  have count : blocks.length = sizes.length := by
    simpa using congrArg List.length lengths
  have total : blocks.flatten.length = sizes.sum := by rw [List.length_flatten, lengths]
  have missed : blocks.flatten ⊆ labels.drop (q*d) := by
    intro x hx
    apply untested labels d q x (allX x)
    intro i hi selected
    obtain ⟨b, hb, xb⟩ := List.mem_flatten.mp hx
    have wi := (agree b hb ⟨i,hi⟩).mp ⟨x, xb, decide_eq_true selected⟩
    have lower : blocks.length ≤ (batch labels d i).length := by
      apply covering_size _ _ nd
      intro c hc
      obtain ⟨y, hy, existsHit⟩ := (agree c hc ⟨i,hi⟩).mpr wi
      exact ⟨y, hy, of_decide_eq_true existsHit⟩
    have upper : (batch labels d i).length ≤ d := List.length_take_le _ _
    have defd : d = sizes.length - 1 := rfl
    omega
  have limit := Static.subsetLength nd missed
  rw [total, List.length_drop] at limit
  have test : labels.length - sizes.sum < q*d := by
    apply (Nat.div_lt_iff_lt_mul (by unfold d; omega : 0 < d)).mp
    exact Nat.lt_succ_self _
  omega

/-! ## Enumerating only two sides -/

private theorem choose_spec {xs ys : List X} {k : Nat} (mem : ys ∈ Upper.choose xs k) :
    ys.Sublist xs ∧ ys.length = k := by
  induction xs generalizing ys k with
  | nil =>
    cases k with
    | zero => simp [Upper.choose] at mem; subst ys; simp
    | succ k => simp [Upper.choose] at mem
  | cons x xs ih =>
    cases k with
    | zero => simp [Upper.choose] at mem; subst ys; simp
    | succ k =>
      rw [Upper.choose] at mem
      rcases List.mem_append.mp mem with h | h
      · obtain ⟨zs, hz, same⟩ := List.mem_map.mp h
        subst ys
        have spec := ih hz
        exact ⟨spec.1.cons₂ x, by simp [spec.2]⟩
      · have spec := ih h
        exact ⟨spec.1.cons x, spec.2⟩

private def minus (xs ys : List X) : List X := xs.filter fun x => !decide (x ∈ ys)

private def splits (xs : List X) (u : Nat) : List (List X × List X) :=
  (Upper.choose xs u).map fun ys => (ys, minus xs ys)

/-- Choose a k-set, then a u-subset. Never enumerate assignments of
the remaining labels to all the other blocks. -/
def challenges (labels : List X) (k u : Nat) : List (List X × List X) :=
  (Upper.choose labels k).flatMap fun S => splits S u

theorem challenges_length (labels : List X) (k u : Nat) :
    (challenges labels k u).length ≤ bin labels.length k * 2^k := by
  have uniform : ∀ L : List (List X), (∀ S ∈ L, S.length = k) →
      (L.flatMap fun S => splits S u).length = L.length * bin k u := by
    intro L
    induction L with
    | nil => simp
    | cons S L ih =>
      intro lengths
      have tail := ih (fun T hT => lengths T (List.mem_cons_of_mem _ hT))
      have head : (splits S u).length = bin k u := by
        rw [splits, List.length_map, Upper.choose_length, lengths S (by simp)]
      rw [List.flatMap_cons, List.length_append, head, tail, List.length_cons, Nat.succ_mul,
        Nat.add_comm]
  rw [challenges, uniform _ (fun _ h => (choose_spec h).2), Upper.choose_length]
  exact Nat.mul_le_mul_left _ (Growth.bin_le k u)

private def reorder (labels A : List X) : List X := labels.filter fun x => decide (x ∈ A)

private theorem reorder_mem {labels A : List X} (sub : A ⊆ labels) (x : X) :
    x ∈ reorder labels A ↔ x ∈ A := by
  constructor
  · intro hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  · intro hx
    exact List.mem_filter.mpr ⟨sub hx, decide_eq_true hx⟩

private theorem reorder_size {labels A : List X} (sub : A ⊆ labels)
    (h1 : labels.Nodup) (h2 : A.Nodup) : (reorder labels A).length = A.length := by
  apply Nat.le_antisymm
  · exact Static.subsetLength (List.Sublist.nodup List.filter_sublist h1)
      (fun x hx => (reorder_mem sub x).mp hx)
  · exact Static.subsetLength h2 (fun x hx => (reorder_mem sub x).mpr hx)

private theorem reorder_occurs {labels A : List X} (sub : A ⊆ labels)
    (h1 : labels.Nodup) (h2 : A.Nodup) :
    reorder labels A ∈ Upper.choose labels A.length := by
  have h := Upper.choose_filtered (fun x => decide (x ∈ A)) labels
  change reorder labels A ∈ Upper.choose labels (reorder labels A).length at h
  rwa [reorder_size sub h1 h2] at h

theorem valid {labels : List X} {k u : Nat} {p : List X × List X}
    (nd : labels.Nodup) (mem : p ∈ challenges labels k u) :
    (p.1 ++ p.2).Nodup ∧ p.1.length = u ∧ p.2.length = k-u := by
  obtain ⟨S, hS, hm⟩ := List.mem_flatMap.mp mem
  obtain ⟨A, ha, he⟩ := List.mem_map.mp hm
  subst p
  have s := choose_spec hS
  have a := choose_spec ha
  have ndS := s.1.nodup nd
  have ndA := a.1.nodup ndS
  refine ⟨List.nodup_append.mpr ⟨ndA, List.Sublist.nodup List.filter_sublist ndS, ?_⟩,
    a.2, ?_⟩
  · intro x hx y hy same
    subst y
    have no : x ∉ A := by simpa [minus] using (List.mem_filter.mp hy).2
    exact no hx
  · have h : (reorder S A).length + (minus S A).length = S.length :=
      Questions.split_size S (fun x => decide (x ∈ A))
    rw [reorder_size a.1.subset ndS ndA, a.2, s.2] at h
    change (minus S A).length = k-u
    omega

private theorem block_nd {blocks : List (List X)} (nd : blocks.flatten.Nodup)
    {b : List X} (hb : b ∈ blocks) : b.Nodup := by
  induction blocks with
  | nil => simp at hb
  | cons c bs ih =>
    rw [List.flatten_cons] at nd
    obtain ⟨h1, h2, _⟩ := List.nodup_append.mp nd
    rcases List.mem_cons.mp hb with he | ht
    · subst b
      exact h1
    · exact ih h2 ht

/-- A test missing a smallest block and hitting some label of the
remainder rules out the entire m-way collision. -/
theorem of_separation (H : Replay.Table R X) (labels : List X) (sizes : List Nat)
    (u : Nat) (allX : ∀ x, x ∈ labels) (nd : labels.Nodup) (minimum : u ∈ sizes)
    (sep : ∀ p ∈ challenges labels sizes.sum u, ∃ r,
      (∀ x ∈ p.1, H r x = false) ∧ ∃ y ∈ p.2, H r y = true) :
    Avoids H sizes := by
  rintro ⟨blocks, lengths, distinct, W, agree⟩
  have total : blocks.flatten.length = sizes.sum := by rw [List.length_flatten, lengths]
  have existsA : u ∈ blocks.map List.length := by rw [lengths]; exact minimum
  obtain ⟨A, memberA, lenA⟩ := List.mem_map.mp existsA
  let S := reorder labels blocks.flatten
  have domain : blocks.flatten ⊆ labels := fun x _ => allX x
  have hS : S ∈ Upper.choose labels sizes.sum := by
    rw [← total]
    exact reorder_occurs domain nd distinct
  have subA : A ⊆ S := fun x hx =>
    (reorder_mem domain x).mpr (List.mem_flatten.mpr ⟨A, memberA, hx⟩)
  let B := reorder S A
  have hB : B ∈ Upper.choose S u := by
    rw [← lenA]
    exact reorder_occurs subA (List.Sublist.nodup List.filter_sublist nd)
      (block_nd distinct memberA)
  have test : (B, minus S B) ∈ challenges labels sizes.sum u :=
    List.mem_flatMap.mpr ⟨S, hS, List.mem_map.mpr ⟨B, hB, rfl⟩⟩
  obtain ⟨r, misses, y, hy, marked⟩ := sep _ test
  have yu : y ∈ blocks.flatten :=
    (reorder_mem domain y).mp (List.mem_filter.mp hy).1
  obtain ⟨b, hb, hyb⟩ := List.mem_flatten.mp yu
  have yes := (agree b hb r).mp ⟨y, hyb, marked⟩
  obtain ⟨x, hx, markedX⟩ := (agree A memberA r).mpr yes
  have no := misses x ((reorder_mem subA x).mpr hx)
  rw [no] at markedX
  contradiction

/-- Turn a list of hash functions into one binary row per bucket.
The row type is a product, with cardinality fs.length * b. -/
theorem buckets (labels : List X) (sizes : List Nat) (u b : Nat)
    (allX : ∀ x, x ∈ labels) (nd : labels.Nodup) (minimum : u ∈ sizes)
    (fs : List (X → Fin b))
    (sep : ∀ p ∈ challenges labels sizes.sum u,
      ∃ f ∈ fs, ∃ x ∈ p.2, f x ∉ p.1.map f) :
    ∃ H : Replay.Table (Fin fs.length × Fin b) X, Avoids H sizes := by
  let H : Replay.Table (Fin fs.length × Fin b) X :=
    fun r x => decide (fs.get r.1 x = r.2)
  refine ⟨H, of_separation H labels sizes u allX nd minimum ?_⟩
  intro p hp
  obtain ⟨f, hf, x, hx, outside⟩ := sep p hp
  obtain ⟨i, eq⟩ := List.mem_iff_get.mp hf
  refine ⟨(i, f x), ?_, x, hx, ?_⟩
  · intro y hy
    have neq : f y ≠ f x := fun same => outside (List.mem_map.mpr ⟨y, hy, same⟩)
    change decide (fs.get i y = f x) = false
    rw [eq]
    exact decide_eq_false neq
  · change decide (fs.get i x = f x) = true
    rw [eq]
    exact decide_eq_true rfl

end
end EqualUnions.Design
