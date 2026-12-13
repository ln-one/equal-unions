import EqualUnions.Bridge
import EqualUnions.Repair

/-!
# Prescribed collisions and the exact dense converse
-/

namespace EqualUnions.Resolve

open EqualUnions.Repair
variable {X R : Type}

/-- No disjoint blocks of these exact sizes have a common union.
The type X is the entire label universe. -/
def Avoids (H : Replay.Table R X) (sizes : List Nat) : Prop :=
  ¬ ∃ blocks : List (List X), blocks.map List.length = sizes ∧ blocks.flatten.Nodup ∧
    ∃ W : R → Prop, ∀ b ∈ blocks, ∀ r, Hit (fun r x => H r x = true) r b ↔ W r

end EqualUnions.Resolve

namespace EqualUnions.Dense

open EqualUnions.Resolve EqualUnions.Bridge EqualUnions.Repair
open Classical
noncomputable section

variable {X R : Type}

/-- Exhaust the dynamic discards. Stop exactly when the surviving pool
has a packing realizing its full word. -/
private theorem pack_pool (H : Replay.Table R X) (rows : List R)
    (allR : ∀ r, r ∈ rows) (m : Nat) (positive : 0 < m)
    (labels : List X) (nd : labels.Nodup) :
    ∃ P deleted : List X, P.Nodup ∧
      Trace (support H) m (fun x => x ∈ labels) deleted ∧
      P.length + deleted.length = labels.length ∧
      Achievable (support H) m (fun x => x ∈ P) (active (support H) (fun x => x ∈ P)) := by
  rcases nextStep (support H) m positive (fun x => x ∈ labels) rows allR with
    ok | ⟨x, remove⟩
  · exact ⟨labels, [], nd, .nil _, by simp, ok⟩
  · have sz := (List.perm_cons_erase remove.1).length_eq
    obtain ⟨P, deleted, hp, path, len, ok⟩ :=
      pack_pool H rows allR m positive (labels.erase x) (nd.erase x)
    refine ⟨P, x :: deleted, hp, ?_, ?_, ok⟩
    · exact .step (fun _ hx => hx) remove (fun _ hx => List.erase_subset hx)
        nd.not_mem_erase path
    · simp only [List.length_cons] at sz ⊢
      omega
termination_by labels.length
decreasing_by
  have sz := (List.perm_cons_erase remove.1).length_eq
  simp only [List.length_cons] at sz
  omega

/-- With at least k labels still available and all target sizes at least
the number of rows, trim to one witness per active row and then pad. -/
theorem from_packing (H : Replay.Table R X) (P : List X) (rows : List R)
    (sizes : List Nat) (allR : ∀ r, r ∈ rows) (nd : P.Nodup)
    (room : sizes.sum ≤ P.length) (big : ∀ u ∈ sizes, rows.length ≤ u)
    (packed : Achievable (support H) sizes.length (fun x => x ∈ P)
      (active (support H) (fun x => x ∈ P))) :
    ¬ Avoids H sizes := by
  intro avoid
  obtain ⟨C, pack⟩ := packed
  let hit := fun r x => H r x = true
  let live := rows.filter fun r => decide (Hit hit r P)
  have occurs : ∀ r, r ∈ live ↔ Hit hit r P :=
    fun r => by simp [live, allR r]
  let ids := List.range sizes.length
  let src := fun i => if hi : i < sizes.length then C ⟨i,hi⟩ else fun _ => False
  let ok := fun b => Inside P b ∧ Covers hit live b ∧ b.length ≤ rows.length
  have unique : ∀ i ∈ ids, ∀ j ∈ ids, ∀ x, src i x → src j x → i = j := by
    intro i hi j hj x hxi hxj
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    exact congrArg Fin.val (pack.separate ⟨i,hi'⟩ ⟨j,hj'⟩ x
      (by simpa [src, hi'] using hxi) (by simpa [src, hj'] using hxj))
  have make : ∀ i ∈ ids, ∃ b : List X, b.Nodup ∧ ok b ∧ ∀ x ∈ b, src i x := by
    intro i hi
    let idx : Fin sizes.length := ⟨i, List.mem_range.mp hi⟩
    let bag := P.filter fun x => decide (C idx x)
    have mem : ∀ x, x ∈ bag ↔ x ∈ P ∧ C idx x := fun x => by simp [bag]
    have cov : Covers hit live bag := by
      intro r hr
      obtain ⟨x, hx, hx'⟩ := (pack.word idx r).mpr ((occurs r).mp hr)
      exact ⟨x, (mem x).mpr ⟨pack.inside idx x hx, hx⟩, hx'⟩
    obtain ⟨b, nodup, subset, cover, bound⟩ := trim_cover hit live bag cov
    refine ⟨b, nodup, ⟨fun x hx => ((mem x).mp (subset x hx)).1, cover, ?_⟩, ?_⟩
    · exact Nat.le_trans bound (List.length_filter_le _ _)
    · intro x hx
      simpa [src, List.mem_range.mp hi, idx] using ((mem x).mp (subset x hx)).2
  obtain ⟨blocks, len, nodup, valid, _⟩ :=
    collect_disjoint ids ok src List.nodup_range unique make
  have arity : sizes.length = blocks.length := by simpa [ids] using len.symm
  obtain ⟨padded, _, lengths, disjoint, inside, covered⟩ :=
    pad hit live P blocks sizes rows.length nd nodup valid arity big room
  exact avoid ⟨padded, lengths, disjoint, fun r => Hit hit r P,
    word_of_covers (fun r => (occurs r).mpr) inside covered⟩

/-- The dichotomy before division by m-1. -/
theorem alternative (H : Replay.Table R X) (labels : List X) (rows : List R)
    (sizes : List Nat) (u : Nat) (uniq : labels.Nodup) (allR : ∀ r, r ∈ rows)
    (arity : 0 < sizes.length) (big : ∀ v ∈ sizes, u ≤ v) (avoid : Avoids H sizes) :
    u < rows.length ∨ labels.length < sizes.sum + (sizes.length - 1) * rows.length := by
  obtain ⟨P, deleted, nd, path, length, ok⟩ :=
    pack_pool H rows allR sizes.length arity labels uniq
  have bound : deleted.length ≤ (sizes.length - 1) * rows.length := by
    have path' : Trace (support H) ((sizes.length - 1) + 1)
        (fun x => x ∈ labels) deleted := by
      rw [Nat.sub_add_cancel arity]
      exact path
    exact fullDiscardBound rows (fun r _ => allR r) path'
  by_cases h : rows.length ≤ u
  · right
    apply Nat.lt_of_not_ge
    intro enough
    have room : sizes.sum ≤ P.length := by omega
    exact from_packing H P rows sizes allR nd room
      (fun v hv => Nat.le_trans h (big v hv)) ok avoid
  · exact .inl (by omega)

/-- Exact dense lower bound. The second argument of min is
ceil((n - k + 1)/(m - 1)) for m at least two and k at most n. -/
theorem dense (H : Replay.Table R X) (labels : List X) (rows : List R)
    (sizes : List Nat) (u : Nat) (uniq : labels.Nodup) (allR : ∀ r, r ∈ rows)
    (arity : 2 ≤ sizes.length) (fits : sizes.sum ≤ labels.length)
    (big : ∀ v ∈ sizes, u ≤ v) (avoid : Avoids H sizes) :
    min (u+1) ((labels.length - sizes.sum) / (sizes.length - 1) + 1) ≤ rows.length := by
  rcases alternative H labels rows sizes u uniq allR (by omega) big avoid with a | b
  · omega
  · have h : (labels.length - sizes.sum) / (sizes.length - 1) < rows.length := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < sizes.length - 1)).mpr
      rw [Nat.mul_comm]
      omega
    omega

/-- In the sparse regime even equality n=2k forces q>u. -/
theorem sparse (H : Replay.Table R X) (labels : List X) (rows : List R)
    (sizes : List Nat) (u : Nat) (_allX : ∀ x, x ∈ labels) (uniq : labels.Nodup)
    (allR : ∀ r, r ∈ rows) (arity : 0 < sizes.length)
    (big : ∀ v ∈ sizes, u ≤ v) (large : 2*sizes.sum ≤ labels.length)
    (avoid : Avoids H sizes) : u < rows.length := by
  rcases alternative H labels rows sizes u uniq allR arity big avoid with a | b
  · exact a
  · apply Nat.lt_of_not_ge
    intro small
    have sum := lower_sum sizes u big
    have bound := Nat.mul_le_mul (Nat.sub_le sizes.length 1) small
    omega

/-- Split by one row and recurse on the remaining rows. -/
theorem constancy_bound (H : Replay.Table R X) (labels : List X)
    (rows : List R) (b : Nat)
    (cap : ∀ S : List X, S.Nodup → S ⊆ labels →
      (∀ x ∈ S, ∀ y ∈ S, ∀ r ∈ rows, H r x = H r y) → S.length ≤ b)
    (nd : labels.Nodup) :
    labels.length ≤ 2 ^ rows.length * b := by
  induction rows generalizing labels with
  | nil =>
    simpa using cap labels nd (fun _ h => h) (by simp)
  | cons r rs ih =>
    have part : ∀ f : X → Bool, (∀ x, f x = true → ∀ y, f y = true → H r x = H r y) →
        (labels.filter f).length ≤ 2 ^ rs.length * b := by
      intro f agree
      apply ih _ _ (List.Sublist.nodup List.filter_sublist nd)
      intro S hs subS mono
      apply cap S hs (fun _ hx => (List.mem_filter.mp (subS hx)).1)
      intro x hx y hy i hi
      rcases List.mem_cons.mp hi with he | ht
      · subst i
        exact agree x (List.mem_filter.mp (subS hx)).2 y (List.mem_filter.mp (subS hy)).2
      · exact mono x hx y hy i ht
    have yes := part (H r) (fun _ hx _ hy => hx.trans hy.symm)
    have no := part (fun x => !(H r x)) (by
      intro x hx y hy
      simp at hx hy
      exact hx.trans hy.symm)
    have split := Questions.split_size labels (H r)
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
    omega

private theorem empty_flatten (sizes : List Nat) :
    (sizes.map fun _ => ([] : List X)).flatten = [] := by
  induction sizes with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- At most k-1 repetitions of a single column are possible. -/
theorem multiplicity (H : Replay.Table R X) (P : List X) (sizes : List Nat)
    (nd : P.Nodup) (positive : ∀ u ∈ sizes, 0 < u) (avoid : Avoids H sizes)
    (same : ∀ x ∈ P, ∀ y ∈ P, ∀ r, H r x = H r y) :
    P.length < sizes.sum := by
  apply Nat.lt_of_not_ge
  intro budget
  let hit := fun r x => H r x = true
  let base := sizes.map fun _ => ([] : List X)
  have nd0 : base.flatten.Nodup := by rw [show base.flatten = [] from empty_flatten sizes]; simp
  have initial : ∀ b ∈ base, Inside P b ∧ Covers hit [] b ∧ b.length ≤ 0 := by
    intro b hb
    obtain ⟨_, _, he⟩ := List.mem_map.mp hb
    subst b
    simp [Inside, Covers]
  obtain ⟨out, _, lengths, unique, inside, _⟩ :=
    pad hit [] P base sizes 0 nd nd0 initial (by simp [base]) (by simp) budget
  apply avoid
  refine ⟨out, lengths, unique, fun r => Hit hit r P, ?_⟩
  intro b hb r
  have contains : ∀ x ∈ b, x ∈ P := fun x hx =>
    inside x (List.mem_flatten.mpr ⟨b, hb, hx⟩)
  constructor
  · rintro ⟨x, hx, hr⟩
    exact ⟨x, contains x hx, hr⟩
  · rintro ⟨x, hx, hr⟩
    have size : b.length ∈ sizes := by
      rw [← lengths]
      exact List.mem_map.mpr ⟨b, hb, rfl⟩
    have nonempty := positive b.length size
    have existsLabel : ∃ y, y ∈ b := by
      cases b with
      | nil => simp at nonempty
      | cons y _ => exact ⟨y, by simp⟩
    obtain ⟨y, hy⟩ := existsLabel
    exact ⟨y, hy, (same y (contains y hy) x hx r).trans hr⟩

/-- The exponential bound from repeated columns, including small u. -/
theorem repetitions (H : Replay.Table R X) (labels : List X) (rows : List R)
    (sizes : List Nat) (nd : labels.Nodup) (allR : ∀ r, r ∈ rows)
    (positive : ∀ u ∈ sizes, 0 < u) (avoid : Avoids H sizes) :
    labels.length ≤ 2 ^ rows.length * (sizes.sum - 1) := by
  apply constancy_bound H labels rows _ _ nd
  intro S hS _ mono
  have cap := multiplicity H S sizes hS positive avoid
    (fun x hx y hy r => mono x hx y hy r (allR r))
  omega

end
end EqualUnions.Dense
