import Std

/-!
# Repairing the good draws

A label shared by two draws or set aside for any reserve is erased.
Repair a missed row from the draw's own reserve. If the total loss
over 2m draws is less than mt, at least m draws need at most t repairs
each. The theorem `repair` keeps these covers and proves disjointness.
-/

namespace EqualUnions.Repair

open Classical
noncomputable section

universe u v w
variable {α : Type u} {ρ : Type v} {ι : Type w}

/-- Every label of a block belongs to the pool. -/
def Inside (pool block : List α) : Prop :=
  ∀ x ∈ block, x ∈ pool

def Hit (hit : ρ → α → Prop) (r : ρ) (block : List α) : Prop :=
  ∃ x ∈ block, hit r x

def Covers (hit : ρ → α → Prop) (rows : List ρ) (block : List α) : Prop :=
  ∀ r ∈ rows, Hit hit r block

/-- A surviving label is exclusive to its draw and outside every reserve. -/
def Safe (ids : List ι) (draw reserve : ι → List α) (i : ι) (x : α) : Prop :=
  ∀ j ∈ ids, (x ∈ draw j → j = i) ∧ x ∉ reserve j

def survivors (ids : List ι) (draw reserve : ι → List α) (i : ι) : List α :=
  (draw i).filter fun x => decide (Safe ids draw reserve i x)

/-- The list of rows actually missed after removing all collisions. -/
def missing (hit : ρ → α → Prop) (rows : List ρ) (ids : List ι)
    (draw reserve : ι → List α) (i : ι) : List ρ :=
  rows.filter fun r => decide (¬ Hit hit r (survivors ids draw reserve i))

def loss (hit : ρ → α → Prop) (rows : List ρ) (ids : List ι)
    (draw reserve : ι → List α) (i : ι) : Nat :=
  (missing hit rows ids draw reserve i).length

theorem mem_survivors {ids : List ι} {draw reserve : ι → List α}
    {i : ι} {x : α} :
    x ∈ survivors ids draw reserve i ↔ x ∈ draw i ∧ Safe ids draw reserve i x := by
  simp [survivors]

private theorem mem_missing {hit : ρ → α → Prop} {rows : List ρ}
    {ids : List ι} {draw reserve : ι → List α} {i : ι} {r : ρ} :
    r ∈ missing hit rows ids draw reserve i ↔
      r ∈ rows ∧ ¬ Hit hit r (survivors ids draw reserve i) := by
  simp [missing]

/-- A designated witness can disappear even though another witness remains.
Charging all lost designated witnesses therefore upper-bounds the true loss. -/
theorem loss_le_witness_deletions (hit : ρ → α → Prop) (rows : List ρ)
    (ids : List ι) (draw reserve : ι → List α) (i : ι) (witness : ρ → α)
    (hw : ∀ r ∈ rows, hit r (witness r)) :
    loss hit rows ids draw reserve i ≤
      (rows.filter fun r => decide (witness r ∉ survivors ids draw reserve i)).length := by
  unfold loss missing
  induction rows with
  | nil => simp
  | cons r rs ih =>
    have ht := ih (fun s hs => hw s (List.mem_cons_of_mem _ hs))
    by_cases hr : Hit hit r (survivors ids draw reserve i)
    · by_cases hz : witness r ∈ survivors ids draw reserve i
      · simpa [List.filter_cons, hr, hz] using ht
      · simpa [hr, hz] using Nat.le_trans ht (Nat.le_succ _)
    · have hz : witness r ∉ survivors ids draw reserve i :=
        fun hm => hr ⟨witness r, hm, hw r (by simp)⟩
      simpa [List.filter_cons, hr, hz] using ht

/-- A reserve can cover any list of rows it hits using at most one distinct
label per row. The same label can serve several rows. -/
theorem trim_cover (hit : ρ → α → Prop) (rs : List ρ) (reserve : List α)
    (h : Covers hit rs reserve) :
    ∃ patch : List α, patch.Nodup ∧ Inside reserve patch ∧
      Covers hit rs patch ∧ patch.length ≤ rs.length := by
  induction rs with
  | nil => exact ⟨[], by simp, by simp [Inside], by simp [Covers], by simp⟩
  | cons r rs ih =>
    obtain ⟨x, hx, hxr⟩ := h r (by simp)
    obtain ⟨xs, hnd, hin, hcov, hlen⟩ :=
      ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    by_cases hm : x ∈ xs
    · refine ⟨xs, hnd, hin, ?_, by simp; omega⟩
      intro s hs
      rcases List.mem_cons.mp hs with he | hmem
      · subst s
        exact ⟨x, hm, hxr⟩
      · exact hcov s hmem
    · refine ⟨x :: xs, List.nodup_cons.mpr ⟨hm, hnd⟩, ?_, ?_, by simpa using hlen⟩
      · intro y hy
        rcases List.mem_cons.mp hy with he | hmem
        · subst y
          exact hx
        · exact hin y hmem
      · intro s hs
        rcases List.mem_cons.mp hs with he | hmem
        · subst s
          exact ⟨x, by simp, hxr⟩
        · obtain ⟨y, hy, hys⟩ := hcov s hmem
          exact ⟨y, List.mem_cons_of_mem _ hy, hys⟩

private theorem nodup_join {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup)
    (sep : ∀ x ∈ xs, x ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    obtain ⟨hne, htail⟩ := List.nodup_cons.mp hx
    refine List.nodup_cons.mpr ⟨?_, ih htail (fun z hz => sep z (List.mem_cons_of_mem _ hz))⟩
    intro hmem
    exact (List.mem_append.mp hmem).elim hne (sep x (by simp))

/-- Repair one draw. All resulting labels come either from its exclusive
survivors or from its own reserve. -/
private theorem repair_one (hit : ρ → α → Prop) (rows : List ρ) (pool : List α)
    (ids : List ι) (draw reserve : ι → List α) (i : ι) (t : Nat)
    (hi : i ∈ ids)
    (hd : (draw i).Nodup ∧ Inside pool (draw i) ∧ (draw i).length ≤ t)
    (hr : Inside pool (reserve i) ∧ Covers hit rows (reserve i))
    (hl : loss hit rows ids draw reserve i ≤ t) :
    ∃ block : List α, block.Nodup ∧
      (Inside pool block ∧ Covers hit rows block ∧ block.length ≤ 2 * t) ∧
      ∀ x ∈ block, x ∈ survivors ids draw reserve i ∨ x ∈ reserve i := by
  let base := survivors ids draw reserve i
  let gaps := missing hit rows ids draw reserve i
  have hcover : Covers hit gaps (reserve i) :=
    fun r hr' => hr.2 r (mem_missing.mp hr').1
  obtain ⟨patch, hpnd, hsub, hcov, hlen⟩ := trim_cover hit gaps (reserve i) hcover
  have hnd : base.Nodup := List.Sublist.nodup List.filter_sublist hd.1
  have hsep : ∀ x ∈ base, x ∉ patch := by
    intro x hx hp
    exact ((mem_survivors.mp hx).2 i hi).2 (hsub x hp)
  have hsrc : ∀ x ∈ base ++ patch, x ∈ base ∨ x ∈ reserve i :=
    fun x hx => (List.mem_append.mp hx).imp id (hsub x)
  refine ⟨base ++ patch, nodup_join hnd hpnd hsep, ⟨?_, ?_, ?_⟩, hsrc⟩
  · intro x hx
    rcases hsrc x hx with hb | hr'
    · exact hd.2.1 x (mem_survivors.mp hb).1
    · exact hr.1 x hr'
  · intro r hr'
    by_cases hb : Hit hit r base
    · obtain ⟨x, hx, hh⟩ := hb
      exact ⟨x, List.mem_append.mpr (.inl hx), hh⟩
    · obtain ⟨x, hx, hh⟩ := hcov r (mem_missing.mpr ⟨hr', hb⟩)
      exact ⟨x, List.mem_append.mpr (.inr hx), hh⟩
  · have hb : base.length ≤ (draw i).length := List.length_filter_le _ _
    have hbase : base.length ≤ t := Nat.le_trans hb hd.2.2
    have hpatch : patch.length ≤ t := Nat.le_trans hlen hl
    rw [List.length_append]
    omega

/-- Charging t to every index outside the filter. -/
private theorem count_bound (f : ι → Nat) (t : Nat) (ids : List ι) :
    ids.length * t ≤ (ids.map f).sum +
      (ids.filter fun i => decide (f i ≤ t)).length * t := by
  induction ids with
  | nil => simp
  | cons i ids ih =>
    by_cases h : f i ≤ t
    · simp [h, Nat.add_mul]
      omega
    · simp [h, Nat.add_mul]
      omega

private theorem choose_indices (f : ι → Nat) (m t : Nat) (ids : List ι)
    (distinct : ids.Nodup) (count : ids.length = 2 * m)
    (bound : (ids.map f).sum < m * t) :
    ∃ kept : List ι, kept.Nodup ∧ kept.length = m ∧
      ∀ i ∈ kept, i ∈ ids ∧ f i ≤ t := by
  let good := ids.filter fun i => decide (f i ≤ t)
  have charge : ids.length * t ≤ (ids.map f).sum + good.length * t :=
    count_bound f t ids
  have enough : m ≤ good.length := by
    apply Nat.le_of_not_gt
    intro h
    have hmul := Nat.mul_le_mul_right t (Nat.le_of_lt h)
    rw [count, Nat.two_mul, Nat.add_mul] at charge
    omega
  have hnd : good.Nodup := List.Sublist.nodup List.filter_sublist distinct
  refine ⟨good.take m, hnd.sublist (List.take_sublist _ _),
    by simp [List.length_take, Nat.min_eq_left enough], ?_⟩
  intro i hi
  have hmem : i ∈ good := List.Sublist.mem hi (List.take_sublist _ _)
  simpa [good] using hmem

/-- Assemble the individually chosen blocks. The source relation supplies
an index for every label, and that index is unique across the chosen draws. -/
theorem collect_disjoint (chosen : List ι) (ok : List α → Prop) (src : ι → α → Prop)
    (distinct : chosen.Nodup)
    (unique : ∀ i ∈ chosen, ∀ j ∈ chosen, ∀ x, src i x → src j x → i = j)
    (make : ∀ i ∈ chosen, ∃ b : List α, b.Nodup ∧ ok b ∧ ∀ x ∈ b, src i x) :
    ∃ blocks : List (List α), blocks.length = chosen.length ∧
      blocks.flatten.Nodup ∧ (∀ b ∈ blocks, ok b) ∧
      ∀ x ∈ blocks.flatten, ∃ i ∈ chosen, src i x := by
  induction chosen with
  | nil => exact ⟨[], by simp, by simp, by simp, by simp⟩
  | cons i ids ih =>
    obtain ⟨hne, ht⟩ := List.nodup_cons.mp distinct
    obtain ⟨b, hb, hok, fromHead⟩ := make i (by simp)
    obtain ⟨tail, hlen, hnd, hall, fromTail⟩ :=
      ih ht (fun j hj k hk => unique j (List.mem_cons_of_mem _ hj) k
        (List.mem_cons_of_mem _ hk)) (fun j hj => make j (List.mem_cons_of_mem _ hj))
    refine ⟨b :: tail, by simp [hlen], ?_, ?_, ?_⟩
    · apply nodup_join hb hnd
      intro x hx hy
      obtain ⟨j, hj, hsrc⟩ := fromTail x hy
      have he := unique i (by simp) j (List.mem_cons_of_mem _ hj) x (fromHead x hx) hsrc
      exact hne (he.symm ▸ hj)
    · intro y hy
      rcases List.mem_cons.mp hy with he | hm
      · subst y
        exact hok
      · exact hall y hm
    · intro x hx
      rw [List.flatten_cons] at hx
      rcases List.mem_append.mp hx with h | h
      · exact ⟨i, by simp, fromHead x h⟩
      · obtain ⟨j, hj, hsrc⟩ := fromTail x h
        exact ⟨j, List.mem_cons_of_mem _ hj, hsrc⟩

/-- Two different draws cannot use the same repaired label. -/
private theorem owner_unique (ids : List ι) (draw reserve : ι → List α)
    (sep : ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → ∀ x ∈ reserve i, x ∉ reserve j)
    (i : ι) (hi : i ∈ ids) (j : ι) (hj : j ∈ ids) (x : α)
    (hx : x ∈ survivors ids draw reserve i ∨ x ∈ reserve i)
    (hy : x ∈ survivors ids draw reserve j ∨ x ∈ reserve j) : i = j := by
  rcases hx with hs | hr
  · have hs' := (mem_survivors.mp hs).2 j hj
    rcases hy with ht | hq
    · exact (hs'.1 (mem_survivors.mp ht).1).symm
    · exact False.elim (hs'.2 hq)
  · rcases hy with ht | hq
    · exact False.elim (((mem_survivors.mp ht).2 i hi).2 hr)
    · exact Classical.byContradiction (fun hne => sep i hi j hj hne x hr hq)

/-- Deterministic extraction of m disjoint covers of size at most 2t.
The initial draw need not itself be a cover. Bounding the aggregate loss
after cleaning is sufficient. Individual reserves have no size limit. -/
theorem repair {hit : ρ → α → Prop} {rows : List ρ} {pool : List α}
    {ids : List ι} {draw reserve : ι → List α} {m t : Nat}
    (distinct : ids.Nodup) (count : ids.length = 2 * m)
    (draws : ∀ i ∈ ids, (draw i).Nodup ∧ Inside pool (draw i) ∧ (draw i).length ≤ t)
    (reserves : ∀ i ∈ ids, Inside pool (reserve i) ∧ Covers hit rows (reserve i))
    (sep : ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → ∀ x ∈ reserve i, x ∉ reserve j)
    (bound : (ids.map (loss hit rows ids draw reserve)).sum < m * t) :
    ∃ blocks : List (List α), blocks.length = m ∧ blocks.flatten.Nodup ∧
      ∀ b ∈ blocks, Inside pool b ∧ Covers hit rows b ∧ b.length ≤ 2 * t := by
  obtain ⟨I, hnd, hlen, good⟩ :=
    choose_indices (loss hit rows ids draw reserve) m t ids distinct count bound
  let ok := fun (b : List α) => Inside pool b ∧ Covers hit rows b ∧ b.length ≤ 2 * t
  let src := fun i x => x ∈ survivors ids draw reserve i ∨ x ∈ reserve i
  obtain ⟨blocks, hn, unique, valid, _⟩ := collect_disjoint I ok src hnd
    (fun i hi j hj => owner_unique ids draw reserve sep i (good i hi).1 j (good j hj).1)
    (fun i hi => repair_one hit rows pool ids draw reserve i t (good i hi).1
      (draws i (good i hi).1) (reserves i (good i hi).1) (good i hi).2)
  exact ⟨blocks, hn.trans hlen, unique, valid⟩

end
end EqualUnions.Repair
