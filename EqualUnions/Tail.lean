import EqualUnions.Upper

/-!
# A tail bound for every retained subfamily at once

An unordered sample is enumerated as a subsequence of a fixed list of
distinct labels. We sum over the possible first exposed label, which
counts each nonempty sample once per member. Thus the argument needs
no choice of a particular ordering, or any independence hypothesis.

At a heavy node at most one label in 128 is cheap. Every other extension
spends a unit of a nonincreasing integer budget. The main theorem
`quarter` bounds all samples containing at least one heavy subfamily
of the prescribed size, including subfamilies chosen adaptively.
-/

namespace EqualUnions.Tail

open EqualUnions.Upper EqualUnions.Counting
open scoped Classical
noncomputable section

variable {X Y : Type}

/-- Set of labels in a list, without their order. -/
def carrier (xs : List X) : X → Prop := fun x => x ∈ xs

def insertLabel (A : X → Prop) (x : X) : X → Prop := fun y => y = x ∨ A y

/-- A bad sample has some heavy subfamily of size b. -/
def bad (heavy : (X → Prop) → Prop) (b : Nat) (ys : List X) : Bool :=
  decide (∃ zs ∈ choose ys b, heavy (carrier zs))

theorem mem_choose {xs ys : List X} {k : Nat} :
    ys ∈ choose xs k ↔ ys.Sublist xs ∧ ys.length = k := by
  induction xs generalizing ys k with
  | nil => cases k <;> cases ys <;> simp [choose]
  | cons x xs ih =>
    cases k with
    | zero =>
      cases ys <;> simp [choose]
    | succ k =>
      rw [choose, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
      constructor
      · rintro (⟨zs, hz, rfl⟩ | ⟨sub, len⟩)
        · obtain ⟨sub, len⟩ := ih.mp hz
          exact ⟨Or.inr ⟨zs, rfl, sub⟩, by simp [len]⟩
        · exact ⟨Or.inl sub, len⟩
      · rintro ⟨sub | ⟨zs, rfl, sub⟩, len⟩
        · exact Or.inr ⟨sub, len⟩
        · exact Or.inl ⟨zs, ih.mpr ⟨sub, Nat.succ.inj len⟩, rfl⟩

theorem choose_nodup {xs : List X} (nd : xs.Nodup) (k : Nat) :
    (choose xs k).Nodup := by
  induction xs generalizing k with
  | nil => cases k <;> simp [choose]
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    cases k with
    | zero => simp [choose]
    | succ k =>
      rw [choose, List.nodup_append]
      refine ⟨?_, ih tail (k+1), ?_⟩
      · apply List.Pairwise.map (R := fun a b => a ≠ b)
        · intro a b h eq
          exact h (List.cons.inj eq).2
        · exact ih tail k
      · intro y hy z hz eq
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy
        subst z
        exact fresh ((mem_choose.mp hz).1.subset (List.mem_cons_self ..))

private theorem recover_order {xs ys : List X} (nd : xs.Nodup) (sub : ys.Sublist xs) :
    xs.filter (fun x => decide (carrier ys x)) = ys := by
  induction sub with
  | slnil => rfl
  | @cons ys xs x sub ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have absent : ¬ carrier ys x := fun hx => fresh (sub.subset hx)
    simp [absent, ih tail]
  | @cons₂ ys xs x sub ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have equal : xs.filter (fun y => decide (carrier (x :: ys) y)) =
        xs.filter (fun y => decide (carrier ys y)) := by
      apply List.filter_congr
      intro y hy
      have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
      simp [carrier, ne]
    have first : carrier (x :: ys) x := List.mem_cons_self ..
    simp [first, equal, ih tail]

theorem carrier_inj {V ys zs : List X} (nd : V.Nodup)
    (hy : ys.Sublist V) (hz : zs.Sublist V) (same : carrier ys = carrier zs) :
    ys = zs := by
  have eq := recover_order nd hy
  rw [same, recover_order nd hz] at eq
  exact eq.symm

theorem carrier_nodup {V : List X} {sets : List (List X)}
    (nd : V.Nodup) (unique : sets.Nodup) (inside : ∀ ys ∈ sets, ys.Sublist V) :
    (sets.map carrier).Nodup := by
  induction sets with
  | nil => simp
  | cons ys rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    have sub : ∀ zs ∈ rest, zs.Sublist V :=
      fun zs hz => inside zs (List.mem_cons.mpr (Or.inr hz))
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih tail sub⟩
    intro mem
    obtain ⟨zs, hz, same⟩ := List.mem_map.mp mem
    have eq := carrier_inj nd (sub zs hz) (inside ys (List.mem_cons_self ..)) same
    exact fresh (eq ▸ hz)

theorem good_subset {heavy : (X → Prop) → Prop} {b : Nat} {xs ys : List X}
    (nd : xs.Nodup) (ny : ys.Nodup) (sub : ys ⊆ xs) (size : ys.length = b)
    (ok : bad heavy b xs = false) : ¬ heavy (carrier ys) := by
  let f := fun y => decide (carrier ys y)
  let zs := xs.filter f
  have same : carrier zs = carrier ys := by
    funext y
    apply propext
    simp only [carrier, zs, f, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨sub h, h⟩⟩
  have length : zs.length = ys.length := by
    exact Nat.le_antisymm
      (Static.subsetLength (nd.filter f) (fun {x} hx => (congrFun same x).mp hx))
      (Static.subsetLength ny (fun {x} hx => (congrFun same x).mpr hx))
  have mem : zs ∈ choose xs b := mem_choose.mpr ⟨List.filter_sublist, length.trans size⟩
  intro hy
  exact of_decide_eq_false ok ⟨zs, mem, same.symm ▸ hy⟩

/-! ## Exact counting over the possible first exposed labels -/

private def sumOn (xs : List X) (f : X → Nat) := (xs.map f).sum

@[simp] private theorem sum_nil (f : X → Nat) : sumOn [] f = 0 := rfl
@[simp] private theorem sum_cons (f : X → Nat) (x : X) (xs : List X) :
    sumOn (x :: xs) f = f x + sumOn xs f := rfl

private theorem sum_const (xs : List X) (c : Nat) :
    sumOn xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [sum_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem sum_append (xs ys : List X) (f : X → Nat) :
    sumOn (xs ++ ys) f = sumOn xs f + sumOn ys f := by
  simp [sumOn]

private theorem sum_map (xs : List X) (f : Y → Nat) (g : X → Y) :
    sumOn (xs.map g) f = sumOn xs (fun x => f (g x)) := by
  simp [sumOn, Function.comp_def]

private theorem sum_add (xs : List X) (f g : X → Nat) :
    sumOn xs (fun x => f x + g x) = sumOn xs f + sumOn xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [sum_cons, ih, sum_cons, sum_cons]; omega

private theorem sum_scale (xs : List X) (k : Nat) (f : X → Nat) :
    sumOn xs (fun x => k * f x) = k * sumOn xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [sum_cons, ih, sum_cons, Nat.mul_add]

private theorem sum_le {xs : List X} {f g : X → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    sumOn xs f ≤ sumOn xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [sum_cons, sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem sum_eq {xs : List X} {f g : X → Nat} (h : ∀ x ∈ xs, f x = g x) :
    sumOn xs f = sumOn xs g :=
  Nat.le_antisymm (sum_le fun x hx => Nat.le_of_eq (h x hx))
    (sum_le fun x hx => Nat.le_of_eq (h x hx).symm)

private theorem sum_indicator (xs : List X) (test : X → Bool) :
    sumOn xs (fun x => if test x then 1 else 0) = (xs.filter test).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : test x <;> simp [h, ih, Nat.add_comm]

private abbrev Score (X : Type) := (X → Prop) → Nat

private def mass (xs : List X) (d : Nat) (f : Score X) :=
  sumOn (choose xs d) (fun ys => f (carrier ys))

private def withLabel (f : Score X) (x : X) : Score X :=
  fun A => f (insertLabel A x)

private theorem carrier_cons (x : X) (ys : List X) :
    carrier (x :: ys) = insertLabel (carrier ys) x := by
  funext y
  exact propext List.mem_cons

private theorem mass_zero (xs : List X) (f : Score X) : mass xs 0 f = f (carrier []) := by
  cases xs <;> simp [mass, choose]

private theorem mass_cons (x : X) (xs : List X) (k : Nat) (f : Score X) :
    mass (x :: xs) (k + 1) f = mass xs k (withLabel f x) + mass xs (k + 1) f := by
  unfold mass
  rw [choose, sum_append, sum_map]
  simp only [carrier_cons, withLabel]

private theorem label_swap (A : X → Prop) (x y : X) :
    insertLabel (insertLabel A x) y = insertLabel (insertLabel A y) x := by
  funext z
  exact propext (or_left_comm)

private theorem swap (f : Score X) (x y : X) :
    withLabel (withLabel f x) y = withLabel (withLabel f y) x := by
  funext A
  exact congrArg f (label_swap A y x)

/-- Summing over the first exposed label counts each sample of size k+1
exactly k+1 times. This is the sampling-without-replacement recurrence. -/
private theorem first_label (xs : List X) (nd : xs.Nodup) (k : Nat) (f : Score X) :
    sumOn xs (fun x => mass (xs.erase x) k (withLabel f x)) =
      (k + 1) * mass xs (k + 1) f := by
  induction xs generalizing k f with
  | nil => simp [mass, choose]
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [sum_cons, List.erase_cons_head, mass_cons]
    cases k with
    | zero =>
      have equal :
          sumOn xs (fun y => mass ((x :: xs).erase y) 0 (withLabel f y)) =
          sumOn xs (fun y => mass (xs.erase y) 0 (withLabel f y)) := by
        simp only [mass_zero]
      rw [equal, ih tail 0 f]
      simp
    | succ k =>
      have equal :
          sumOn xs (fun y => mass ((x :: xs).erase y) (k + 1) (withLabel f y)) =
          sumOn xs (fun y => mass (xs.erase y) k (withLabel (withLabel f x) y) +
                            mass (xs.erase y) (k + 1) (withLabel f y)) := by
        apply sum_eq
        intro y hy
        have ne : x ≠ y := fun eq => fresh (eq.symm ▸ hy)
        rw [List.erase_cons_tail (by simpa using ne), mass_cons, swap f y x]
      rw [equal, sum_add, ih tail k (withLabel f x), ih tail (k + 1) f,
          Nat.mul_add, Nat.succ_mul (k + 1) (mass xs (k + 1) (withLabel f x))]
      omega

private theorem sum_if (xs : List X) (p : X → Bool) (c : Nat) :
    sumOn xs (fun x => if p x then c else 0) = c * (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases h : p x <;> simp [h, ih, Nat.mul_succ, Nat.add_comm]

/-- Accounting for the already exposed set A. -/
private def markedMass (heavy : (X → Prop) → Prop) (A : X → Prop) : Score X :=
  fun B => if heavy (fun y => B y ∨ A y) then 1 else 0

private theorem next_mass (heavy : (X → Prop) → Prop) (A : X → Prop) (x : X) :
    withLabel (markedMass heavy A) x = markedMass heavy (insertLabel A x) := by
  funext B
  have eq : (fun y => insertLabel B x y ∨ A y) =
            (fun y => B y ∨ insertLabel A x y) := by
    funext y
    simp only [insertLabel, or_assoc, or_left_comm]
  unfold withLabel markedMass
  rw [eq]

private theorem marked_empty (heavy : (X → Prop) → Prop) (A : X → Prop) :
    markedMass heavy A (carrier []) = if heavy A then 1 else 0 := by
  have eq : (fun y => carrier [] y ∨ A y) = A := by funext y; simp [carrier]
  unfold markedMass
  rw [eq]

private theorem light_zero (heavy : (X → Prop) → Prop)
    (mono : ∀ A x, heavy (insertLabel A x) → heavy A)
    (A : X → Prop) (light : ¬ heavy A) (P : List X) (d : Nat) :
    mass P d (markedMass heavy A) = 0 := by
  have zero (ys : List X) : markedMass heavy A (carrier ys) = 0 := by
    induction ys generalizing A with
    | nil => rw [marked_empty, if_neg light]
    | cons x xs ih =>
      rw [carrier_cons]
      change withLabel (markedMass heavy A) x (carrier xs) = 0
      rw [next_mass]
      exact ih _ (fun h => light (mono _ x h))
  unfold mass
  simp only [zero, sum_const, Nat.mul_zero]

/-- In a heavy node, a cheap child may retain the whole budget, incurring
a factor of 128. Every other child drops the budget by at least one.
The sum of these multipliers over all children is at most twice the
number of available labels. -/
private theorem tree_bound (V : List X) (t : Nat)
    (heavy : (X → Prop) → Prop) (cheap : (X → Prop) → X → Bool)
    (budget : (X → Prop) → Nat) (nd : V.Nodup) (large : 2*t ≤ V.length)
    (rare : ∀ (A : X → Prop) (P : List X), P.Sublist V → V.length ≤ P.length + t →
      heavy A → 128 * (P.filter (cheap A)).length ≤ P.length)
    (mono : ∀ A x, heavy (insertLabel A x) → heavy A)
    (paid : ∀ A x, budget (insertLabel A x) + (if cheap A x then 0 else 1) ≤ budget A)
    (d : Nat) (A : X → Prop) (P : List X) (sub : P.Sublist V)
    (room : V.length + d ≤ P.length + t) :
    128^d * mass P d (markedMass heavy A) ≤ 128^(budget A) * 2^d * bin P.length d := by
  induction d generalizing A P with
  | zero =>
    rw [mass_zero, marked_empty, bin_zero, Nat.pow_zero, Nat.one_mul,
        Nat.mul_one, Nat.mul_one]
    split
    · exact Nat.pow_pos (by decide)
    · exact Nat.zero_le _
  | succ d ih =>
    by_cases active : heavy A
    · have sparse := rare A P sub (by omega) active
      let D := 128^(budget A) * 2^d * bin (P.length - 1) d
      have child (x : X) (hx : x ∈ P) :
          128^(d+1) * mass (P.erase x) d (withLabel (markedMass heavy A) x) ≤
            D + (if cheap A x then 128 * D else 0) := by
        have len := List.length_erase_of_mem hx
        have inductiveBound := ih (insertLabel A x) (P.erase x) (List.erase_sublist.trans sub)
          (by omega)
        rw [len] at inductiveBound
        have charge := paid A x
        rw [next_mass, Nat.pow_succ, Nat.mul_comm (128^d), Nat.mul_assoc]
        cases h : cheap A x with
        | true =>
          simp only [h, if_true, Nat.add_zero] at charge ⊢
          have lower : 128 ^ budget (insertLabel A x) ≤ 128 ^ budget A :=
            Nat.pow_le_pow_right (by decide) charge
          have small := Nat.le_trans inductiveBound
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lower))
          exact Nat.le_trans (Nat.mul_le_mul_left 128 small) (Nat.le_add_left _ _)
        | false =>
          simp only [h, Bool.false_eq_true, if_false, Nat.add_zero] at charge ⊢
          have lower : 128 ^ (budget (insertLabel A x)+1) ≤ 128 ^ budget A :=
            Nat.pow_le_pow_right (by decide) charge
          rw [Nat.pow_succ, Nat.mul_comm] at lower
          apply Nat.le_trans (Nat.mul_le_mul_left 128 inductiveBound)
          rw [← Nat.mul_assoc, ← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lower)
      have bound := sum_le child
      rw [sum_scale, first_label P (sub.nodup nd), sum_add, sum_const, sum_if] at bound
      have coefficient :
          P.length * D + 128 * D * (P.filter (cheap A)).length ≤ 2 * P.length * D := by
        rw [Nat.mul_right_comm 128 D, ← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      have basis : (d+1) * bin P.length (d+1) = P.length * bin (P.length-1) d := by
        cases h : P.length with
        | zero => omega
        | succ n => exact step n d
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d)
      calc
        (d+1) * (128^(d+1) * mass P (d+1) (markedMass heavy A))
            = 128^(d+1) * ((d+1) * mass P (d+1) (markedMass heavy A)) := by ac_rfl
        _ ≤ 2 * P.length * D := Nat.le_trans bound coefficient
        _ = (128^(budget A) * 2^(d+1)) * (P.length * bin (P.length-1) d) := by
              unfold D
              rw [Nat.pow_succ 2]
              ac_rfl
        _ = (d+1) * (128^(budget A) * 2^(d+1) * bin P.length (d+1)) := by
              rw [← basis]
              ac_rfl
    · rw [light_zero _ mono _ active, Nat.mul_zero]
      exact Nat.zero_le _

/-! ## Exact extension counts for unordered subsets -/

private theorem choose_large {xs : List X} {k : Nat} (h : xs.length < k) :
    choose xs k = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro ys hy
  obtain ⟨sub, len⟩ := mem_choose.mp hy
  have size := sub.length_le
  omega

private theorem choose_full (xs : List X) : choose xs xs.length = [xs] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, choose, ih, choose_large (Nat.lt_succ_self _)]
    rfl

private theorem mass_full (xs : List X) (k : Nat) (size : xs.length = k) (f : Score X) :
    mass xs k f = f (carrier xs) := by
  subst k
  rw [mass, choose_full, sum_cons, sum_nil, Nat.add_zero]

private def extended (xs : List X) (k b : Nat) (f : Score X) : Nat :=
  sumOn (choose xs k) (fun ys => mass ys b f)

/-- Count every occurrence of a b-subset among the samples of size b+a.
Its multiplicity depends only on the ambient size and the two sizes. -/
private theorem extension_count (xs : List X) (b a : Nat) (f : Score X) :
    extended xs (b + a) b f = bin (xs.length - b) a * mass xs b f := by
  induction xs generalizing b a f with
  | nil =>
    cases b with
    | zero =>
      cases a with
      | zero => simp [extended, mass, choose]
      | succ a => simp [extended, choose, bin]
    | succ b =>
      rw [extended, choose_large (by simp; omega), mass, choose]
      simp
  | cons x xs ih =>
    cases b with
    | zero =>
      simp only [extended, mass_zero, sum_const, choose_length, Nat.zero_add, Nat.sub_zero]
    | succ b =>
      cases a with
      | zero =>
        rw [Nat.add_zero, bin_zero, Nat.one_mul, extended, mass]
        apply sum_eq
        intro ys hy
        exact mass_full ys _ (mem_choose.mp hy).2 f
      | succ a =>
        have split :
            extended (x :: xs) (b + 1 + (a + 1)) (b + 1) f =
              extended xs (b + (a + 1)) b (withLabel f x) +
              extended xs (b + 1 + a) (b + 1) f +
              extended xs (b + 1 + (a + 1)) (b + 1) f := by
          unfold extended
          rw [show b + 1 + (a + 1) = b + 1 + a + 1 by omega, choose, sum_append, sum_map]
          simp only [mass_cons]
          rw [sum_add, show b + (a + 1) = b + 1 + a by omega]
        rw [split, ih b (a+1) (withLabel f x), ih (b+1) a f, ih (b+1) (a+1) f,
            mass_cons, List.length_cons, Nat.succ_sub_succ_eq_sub, Nat.mul_add,
            Nat.add_assoc, ← Nat.add_mul]
        by_cases enough : b + 1 ≤ xs.length
        · rw [← pascal, show xs.length - (b + 1) + 1 = xs.length - b by omega]
        · have empty : mass xs (b+1) f = 0 := by
            rw [mass, choose_large (by omega), sum_nil]
          rw [empty, Nat.mul_zero, Nat.mul_zero]

private theorem mass_one (xs : List X) (b : Nat) :
    mass xs b (fun _ => 1) = bin xs.length b := by
  rw [mass, sum_const, choose_length, Nat.mul_one]

private theorem double_count (xs : List X) (b a : Nat) :
    bin (xs.length - b) a * bin xs.length b =
    bin (b + a) b * bin xs.length (b + a) := by
  rw [← mass_one xs b, ← extension_count, extended]
  calc
    _ = sumOn (choose xs (b+a)) (fun _ => bin (b+a) b) := by
          apply sum_eq
          intro ys hy
          rw [mass_one, (mem_choose.mp hy).2]
    _ = _ := by rw [sum_const, choose_length, Nat.mul_comm]

private theorem bin_le (n k : Nat) : bin n k ≤ 2 ^ n := by
  induction n generalizing k with
  | zero => cases k <;> simp [bin]
  | succ n ih =>
    cases k with
    | zero => rw [bin_zero]; exact Nat.one_le_pow _ _ (by decide)
    | succ k =>
      rw [pascal, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add (ih k) (ih (k+1))

private theorem mass_initial (xs : List X) (b : Nat) (heavy : (X → Prop) → Prop) :
    mass xs b (markedMass heavy (fun _ => False)) =
    ((choose xs b).filter (fun ys => decide (heavy (carrier ys)))).length := by
  rw [mass, ← sum_indicator]
  simp [markedMass]

private theorem count_bad (xs : List X) (b a : Nat) (heavy : (X → Prop) → Prop) :
    ((choose xs (b+a)).filter (bad heavy b)).length ≤
    bin (xs.length - b) a * mass xs b (markedMass heavy (fun _ => False)) := by
  rw [← extension_count, extended, ← sum_indicator]
  apply sum_le
  intro ys _
  split
  next h =>
    obtain ⟨zs, mem, isHeavy⟩ := of_decide_eq_true h
    rw [mass_initial]
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨mem, decide_eq_true isHeavy⟩)
  next => exact Nat.zero_le _

/-- A union bound over all b-sets contained in each (b+a)-set.
Both sides count subsequences in ambient order and so have no ordering
factor. The loss is at most 2^(b+a). -/
private theorem extend_quarter (xs : List X) (b a : Nat) (heavy : (X → Prop) → Prop)
    (control : 4 * 2^(b+a) * mass xs b (markedMass heavy (fun _ => False)) ≤
      bin xs.length b) :
    4 * ((choose xs (b+a)).filter (bad heavy b)).length ≤ bin xs.length (b+a) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 2) (n := b+a) (by decide))
  calc
    _ ≤ 2^(b+a) * (4 * (bin (xs.length - b) a *
          mass xs b (markedMass heavy (fun _ => False)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (count_bad xs b a heavy))
    _ = bin (xs.length - b) a * (4 * 2^(b+a) *
          mass xs b (markedMass heavy (fun _ => False))) := by ac_rfl
    _ ≤ bin (xs.length - b) a * bin xs.length b := Nat.mul_le_mul_left _ control
    _ = bin (b+a) b * bin xs.length (b+a) := double_count xs b a
    _ ≤ _ := Nat.mul_le_mul_right _ (bin_le (b+a) b)

private theorem exponent_bound (t b k : Nat) (ht : 2 ≤ t) (hb : b = t - t / 2)
    (hk : k ≤ t / 8) :
    4 * 2^t * (128^k * 2^b) ≤ 128^b := by
  have exponents : 2 + t + (7*k + b) ≤ 7*b := by omega
  have power := Nat.pow_le_pow_right (n := 2) (by decide) exponents
  rw [Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_mul, Nat.pow_mul] at power
  exact power

/-- At most a quarter of all t-subsets contain a heavy subset of size
t minus floor(t/2). The bound on cheap choices is required only while
the current node is heavy and at least |V| - t labels remain. -/
theorem quarter (V : List X) (t : Nat)
    (heavy : (X → Prop) → Prop) (cheap : (X → Prop) → X → Bool)
    (budget : (X → Prop) → Nat) (nd : V.Nodup) (ht : 2 ≤ t)
    (large : 2*t ≤ V.length) (start : budget (fun _ => False) ≤ t/8)
    (rare : ∀ (A : X → Prop) (P : List X), P.Sublist V → V.length ≤ P.length + t →
      heavy A → 128 * (P.filter (cheap A)).length ≤ P.length)
    (mono : ∀ A x, heavy (insertLabel A x) → heavy A)
    (paid : ∀ A x, budget (insertLabel A x) + (if cheap A x then 0 else 1) ≤ budget A) :
    4 * ((choose V t).filter (bad heavy (t - t/2))).length ≤ bin V.length t := by
  let b := t - t/2
  let first : X → Prop := fun _ => False
  have bound := tree_bound V t heavy cheap budget nd large rare mono paid b first V
    (List.Sublist.refl V) (by unfold b; omega)
  have exponents := exponent_bound t b (budget first) ht rfl start
  have control : 4 * 2^t * mass V b (markedMass heavy first) ≤ bin V.length b := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 128) (n := b) (by decide))
    calc
      _ = 4 * 2^t * (128^b * mass V b (markedMass heavy first)) := by ac_rfl
      _ ≤ 4 * 2^t * (128^(budget first) * 2^b * bin V.length b) :=
        Nat.mul_le_mul_left _ bound
      _ = 4 * 2^t * (128^(budget first) * 2^b) * bin V.length b := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ exponents
  have size : b + t/2 = t := by unfold b; omega
  have final := extend_quarter V b (t/2) heavy
  rw [size] at final
  exact final control

end
end EqualUnions.Tail
