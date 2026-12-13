import EqualUnions.RepairPadding
import EqualUnions.RepairLoss

/-!
# Independent draws and a common shift

Choose the draws independently. A single uniform shift assigns distinct
reserves and makes each draw's reserve uniform. The theorem
`prescribed_collision` combines these two counts with the loss bound
and the deterministic repair.
-/

namespace EqualUnions.Repair

open Classical
noncomputable section

universe u v
variable {α : Type u} {ρ : Type v}

variable {X : Type u} {Y : Type v}

attribute [local simp] mass_nil mass_cons

private def pairs (xs : List X) (ys : List Y) : List (X × Y) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

private theorem pairs_length (xs : List X) (ys : List Y) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    change ((ys.map fun y => (x, y)) ++ pairs xs ys).length = _
    simp [ih, Nat.add_mul, Nat.add_comm]

private theorem mem_pairs {xs : List X} {ys : List Y} {o : X × Y}
    (h : o ∈ pairs xs ys) : o.1 ∈ xs ∧ o.2 ∈ ys := by
  obtain ⟨x, hx, hpair⟩ := List.mem_flatMap.mp h
  obtain ⟨y, hy, he⟩ := List.mem_map.mp hpair
  subst o
  exact ⟨hx, hy⟩

private theorem mass_map (xs : List X) (g : X → Y) (f : Y → Nat) :
    mass (xs.map g) f = mass xs (fun x => f (g x)) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem mass_append (xs ys : List X) (f : X → Nat) :
    mass (xs ++ ys) f = mass xs f + mass ys f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem mass_pairs (xs : List X) (ys : List Y) (f : X × Y → Nat) :
    mass (pairs xs ys) f = mass xs (fun x => mass ys (fun y => f (x, y))) := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    change mass ((ys.map fun y => (x, y)) ++ pairs xs ys) f = _
    rw [mass_append, mass_map, ih, mass_cons]

private theorem condition_first (xs : List X) (ys : List Y) (f : X × Y → Nat) {h : Nat}
    (bound : ∀ x ∈ xs, h * mass ys (fun y => f (x, y)) ≤ ys.length) :
    h * mass (pairs xs ys) f ≤ (pairs xs ys).length := by
  rw [mass_pairs, pairs_length, mass_swap xs ys (fun x y => f (x, y))]
  exact mass_le_columns (fun y x => f (x, y)) bound

private theorem condition_second (xs : List X) (ys : List Y) (f : X × Y → Nat) {h : Nat}
    (bound : ∀ y ∈ ys, h * mass xs (fun x => f (x, y)) ≤ xs.length) :
    h * mass (pairs xs ys) f ≤ (pairs xs ys).length := by
  rw [mass_pairs, pairs_length, Nat.mul_comm xs.length ys.length]
  exact mass_le_columns (fun x y => f (x, y)) bound

private def prepend (i : Nat) (p : List α × (Nat → List α)) (j : Nat) : List α :=
  if j = i then p.1 else p.2 j

/-- One independent draw with replacement at every requested index. -/
private def tuples (D : List (List α)) : List Nat → List (Nat → List α)
  | [] => [fun _ => []]
  | i :: is => (pairs D (tuples D is)).map (prepend i)

private theorem tuples_nonempty (D : List (List α)) (ids : List Nat) (h : 0 < D.length) :
    0 < (tuples D ids).length := by
  induction ids with
  | nil => simp [tuples]
  | cons i is ih =>
    rw [tuples, List.length_map, pairs_length]
    exact Nat.mul_pos h ih

private theorem mem_tuples {D : List (List α)} {ids : List Nat}
    {draw : Nat → List α} (hd : draw ∈ tuples D ids)
    {i : Nat} (hi : i ∈ ids) : draw i ∈ D := by
  induction ids generalizing draw with
  | nil => simp at hi
  | cons j js ih =>
    rw [tuples] at hd
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hd
    subst draw
    obtain ⟨hx, hy⟩ := mem_pairs hp
    by_cases same : i = j
    · simpa [prepend, same] using hx
    · have htail := (List.mem_cons.mp hi).resolve_left same
      simpa [prepend, same] using ih hy htail

private theorem one_coordinate (D : List (List α)) (ids : List Nat)
    (i : Nat) (hi : i ∈ ids) (f : List α → Nat) {h : Nat}
    (bound : h * mass D f ≤ D.length) :
    h * mass (tuples D ids) (fun d => f (d i)) ≤ (tuples D ids).length := by
  induction ids with
  | nil => simp at hi
  | cons j js ih =>
    rw [tuples, mass_map, List.length_map]
    by_cases same : i = j
    · apply condition_second
      intro d _
      simpa [prepend, same] using bound
    · apply condition_first
      intro x _
      simpa [prepend, same] using ih ((List.mem_cons.mp hi).resolve_left same)

/-- Fix the first of two different coordinates before applying the marginal
bound on the other. This is a direct identity for finite lists. -/
private theorem two_coordinates (D : List (List α)) (ids : List Nat)
    (i j : Nat) (hi : i ∈ ids) (hj : j ∈ ids) (ne : i ≠ j)
    (f : List α → List α → Nat) {h : Nat}
    (bound : ∀ x, h * mass D (f x) ≤ D.length) :
    h * mass (tuples D ids) (fun d => f (d i) (d j)) ≤ (tuples D ids).length := by
  induction ids with
  | nil => simp at hi
  | cons k ks ih =>
    rw [tuples, mass_map, List.length_map]
    by_cases ik : i = k
    · have jk : j ≠ k := fun he => ne (ik.trans he.symm)
      have hj' := (List.mem_cons.mp hj).resolve_left jk
      apply condition_first
      intro x _
      simpa [prepend, ik, jk] using one_coordinate D ks j hj' (f x) (bound x)
    · have hi' := (List.mem_cons.mp hi).resolve_left ik
      by_cases jk : j = k
      · apply condition_second
        intro d _
        simpa [prepend, ik, jk] using bound (d i)
      · have hj' := (List.mem_cons.mp hj).resolve_left jk
        apply condition_first
        intro x _
        simpa [prepend, ik, jk] using ih hi' hj'

/-! ## Uniform cyclic shifts of disjoint reserves -/

/-- Each shift assigns distinct reserves to all slots. For a fixed slot,
different shifts use different reserves. Full independence between the
reserve indices is unnecessary. -/
private def shift (h s i : Nat) : Nat :=
  if s + i < h then s + i else s + i - h

private theorem shift_lt {h s i : Nat} (hs : s < h) (hi : i < h) :
    shift h s i < h := by
  unfold shift
  split <;> omega

private theorem shift_inj_slot {h s i j : Nat} (hi : i < h) (hj : j < h)
    (he : shift h s i = shift h s j) : i = j := by
  unfold shift at he
  split at he <;> split at he <;> omega

private theorem shift_inj_seed {h s t i : Nat} (hs : s < h) (ht : t < h)
    (he : shift h s i = shift h t i) : s = t := by
  unfold shift at he
  split at he <;> split at he <;> omega

private theorem mass_unique {xs : List X} (p : X → Prop) (nd : xs.Nodup)
    (unique : ∀ x ∈ xs, ∀ y ∈ xs, p x → p y → x = y) :
    mass xs (fun x => bit (p x)) ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hne, ht⟩ := List.nodup_cons.mp nd
    by_cases hx : p x
    · have empty : ∀ y ∈ xs, bit (p y) ≤ 0 := by
        intro y hy
        have nothit : ¬ p y := by
          intro h
          have eq := unique x (by simp) y (List.mem_cons_of_mem _ hy) hx h
          exact hne (eq.symm ▸ hy)
        simp [bit, nothit]
      have hz := mass_le (g := fun _ => 0) empty
      rw [mass_const, Nat.mul_zero] at hz
      rw [mass_cons]
      have he : bit (p x) = 1 := by simp [bit, hx]
      omega
    · have h := ih ht (fun y hy z hz =>
        unique y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz))
      rw [mass_cons]
      have he : bit (p x) = 0 := by simp [bit, hx]
      omega

private theorem reserve_bound (R : Nat → List α) (h : Nat)
    (sep : ∀ i < h, ∀ j < h, i ≠ j → ∀ x ∈ R i, x ∉ R j)
    (i : Nat) (hi : i < h) (x : α) :
    h * mass (List.range h) (fun s => bit (x ∈ R (shift h s i))) ≤
      (List.range h).length := by
  have bound : mass (List.range h) (fun s => bit (x ∈ R (shift h s i))) ≤ 1 := by
    apply mass_unique _ List.nodup_range
    intro s hs t ht hxs hxt
    have hs' := List.mem_range.mp hs
    have ht' := List.mem_range.mp ht
    apply shift_inj_seed (i := i) hs' ht'
    exact Classical.byContradiction (fun hne =>
      sep _ (shift_lt hs' hi) _ (shift_lt ht' hi) hne x hxs hxt)
  simpa using Nat.mul_le_mul_left h bound

theorem lower_sum (sizes : List Nat) (b : Nat) (large : ∀ u ∈ sizes, b ≤ u) :
    sizes.length * b ≤ sizes.sum := by
  induction sizes with
  | nil => simp
  | cons u us ih =>
    have hu := large u (by simp)
    have htail := ih (fun v hv => large v (List.mem_cons_of_mem _ hv))
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul, List.sum_cons]
    omega

/-- Choose all draws and a single shift before performing any repairs.
Independence controls overlap with another draw. Uniformity of the shift
controls overlap with a reserve. -/
private theorem good_draw {hit : ρ → α → Prop} {rows : List ρ}
    {D : List (List α)} {R : Nat → List α} {m t h : Nat}
    (defaultLabel : α) (drawsExist : 0 < D.length)
    (small : ∀ d ∈ D, Covers hit rows d)
    (marginal : ∀ x, h * mass D (fun d => bit (x ∈ d)) ≤ D.length)
    (sep : ∀ i < h, ∀ j < h, i ≠ j → ∀ x ∈ R i, x ∉ R j)
    (positive : 0 < h) (slots : 2*m ≤ h)
    (slack : (2*m) * (rows.length * ((2*m) * 2)) < h * (m*t)) :
    let ids := List.range (2*m)
    ∃ (draw : Nat → List α) (s : Nat), s < h ∧ (∀ i ∈ ids, draw i ∈ D) ∧
      (ids.map (loss hit rows ids draw (fun i => R (shift h s i)))).sum < m*t := by
  have canPick : ∀ (d : List α) (r : ρ), ∃ x, d ∈ D → r ∈ rows → x ∈ d ∧ hit r x := by
    intro d r
    by_cases hd : d ∈ D
    · by_cases hr : r ∈ rows
      · obtain ⟨x, hx, hrx⟩ := small d hd r hr
        exact ⟨x, fun _ _ => ⟨hx, hrx⟩⟩
      · exact ⟨defaultLabel, fun _ hh => False.elim (hr hh)⟩
    · exact ⟨defaultLabel, fun hh => False.elim (hd hh)⟩
  let pick := fun d r => Classical.choose (canPick d r)
  let ids := List.range (2*m)
  let configs := tuples D ids
  let samples := pairs configs (List.range h)
  let d := fun (o : (Nat → List α) × Nat) => o.1
  let reserve := fun (o : (Nat → List α) × Nat) i => R (shift h o.2 i)
  let witness := fun o i r => pick (d o i) r
  have count : ids.length = 2*m := List.length_range
  have nonempty : 0 < samples.length := by
    unfold samples
    rw [pairs_length, List.length_range]
    exact Nat.mul_pos (tuples_nonempty D ids drawsExist) positive
  have existsDraw : ∀ o ∈ samples, ∀ i ∈ ids, d o i ∈ D := by
    intro o ho i hi
    exact mem_tuples (mem_pairs ho).1 hi
  have validWitness : ∀ o ∈ samples, ∀ i ∈ ids, ∀ r ∈ rows,
      witness o i r ∈ d o i ∧ hit r (witness o i r) := by
    intro o ho i hi r hr
    exact Classical.choose_spec (canPick (d o i) r) (existsDraw o ho i hi) hr
  have share : ∀ i ∈ ids, ∀ r ∈ rows, ∀ j ∈ ids,
      h * mass samples (fun o => bit (j ≠ i ∧ witness o i r ∈ d o j)) ≤ samples.length := by
    intro i hi r _ j hj
    apply condition_second
    intro s _
    by_cases he : j = i
    · subst j
      simp [bit, mass_const]
    · have hc := two_coordinates D ids i j hi hj (Ne.symm he)
        (fun x y => bit (pick x r ∈ y)) (fun x => marginal (pick x r))
      simpa [witness, d, he] using hc
  have reserved : ∀ i ∈ ids, ∀ r ∈ rows, ∀ j ∈ ids,
      h * mass samples (fun o => bit (witness o i r ∈ reserve o j)) ≤ samples.length := by
    intro i _ r _ j hj
    apply condition_first
    intro config _
    exact reserve_bound R h sep j (Nat.lt_of_lt_of_le (List.mem_range.mp hj) slots)
      (pick (config i) r)
  obtain ⟨o, ho, hloss⟩ :=
    exists_small_loss hit rows ids samples d reserve witness h m t
      nonempty count validWitness share reserved slack
  have seed : o.2 < h := List.mem_range.mp (mem_pairs ho).2
  exact ⟨d o, o.2, seed, existsDraw o ho, hloss⟩

/--
The small-cover implication with explicit finite probabilities.

* The draw list D is nonempty. Repetitions are allowed and encode weights.
* A label occurs in at most a 1/h fraction of D.
* R indexes h pairwise disjoint covers. Their sizes are unrestricted.
* The scale inequality is satisfied by h = ceil(32 k w / t²), k = sizes.sum.
* The list of active rows contains every row hit by a pool label.

The conclusion is an ordered list of disjoint sets of the requested sizes
whose full OR words agree with that of the pool. No independence hypothesis
is needed. A product of draw lists and a uniform shift are constructed here.
-/
theorem prescribed_collision (hit : ρ → α → Prop) (rows : List ρ) (pool : List α)
    (D : List (List α)) (R : Nat → List α) (m t w h : Nat) (sizes : List Nat)
    (hm : 0 < m) (ht : 0 < t) (htw : t ≤ w) (hw : rows.length ≤ w)
    (scale : 32 * sizes.sum * w ≤ h * (t * t))
    (poolDistinct : pool.Nodup) (complete : ∀ r, Hit hit r pool → r ∈ rows)
    (drawsExist : 0 < D.length)
    (small : ∀ d ∈ D, d.Nodup ∧ Inside pool d ∧ d.length ≤ t ∧ Covers hit rows d)
    (marginal : ∀ x, h * mass D (fun d => bit (x ∈ d)) ≤ D.length)
    (reserves : ∀ i < h, Inside pool (R i) ∧ Covers hit rows (R i))
    (sep : ∀ i < h, ∀ j < h, i ≠ j → ∀ x ∈ R i, x ∉ R j)
    (arity : sizes.length = m) (large : ∀ u ∈ sizes, 2*t ≤ u)
    (budget : sizes.sum ≤ pool.length) :
    ∃ blocks : List (List α), blocks.map List.length = sizes ∧
      blocks.flatten.Nodup ∧ Inside pool blocks.flatten ∧
      ∀ b ∈ blocks, ∀ r, Hit hit r b ↔ Hit hit r pool := by
  have room : 2*m*t ≤ sizes.sum := by
    have hs := lower_sum sizes (2*t) large
    rw [arity] at hs
    simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using hs
  have slots : 2*m ≤ h := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos ht ht)
    rw [← Nat.mul_assoc]
    have hs : sizes.sum * w ≤ 32 * sizes.sum * w :=
      Nat.mul_le_mul_right w (by omega)
    exact Nat.le_trans (Nat.mul_le_mul room htw) (Nat.le_trans hs scale)
  have positive : 0 < h := by omega
  have roomPos : 0 < 2*m*t := Nat.mul_pos (Nat.mul_pos (by decide) hm) ht
  have poolNonempty : pool ≠ [] := by
    intro he
    rw [he, List.length_nil] at budget
    omega
  have slack := numerical_slack hm ht (Nat.lt_of_lt_of_le ht htw) hw room scale
  let ids := List.range (2*m)
  have count : ids.length = 2*m := List.length_range
  obtain ⟨draw, s, seed, existsDraw, hloss⟩ :=
    good_draw (pool.head poolNonempty) drawsExist
      (fun d hd => (small d hd).2.2.2) marginal sep positive slots slack
  let reserve := fun i => R (shift h s i)
  have validDraw : ∀ i ∈ ids, (draw i).Nodup ∧ Inside pool (draw i) ∧ (draw i).length ≤ t := by
    intro i hi
    have hs := small _ (existsDraw i hi)
    exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
  have validSlot : ∀ i ∈ ids, i < h :=
    fun _ hi => Nat.lt_of_lt_of_le (List.mem_range.mp hi) slots
  have validReserve : ∀ i ∈ ids, Inside pool (reserve i) ∧ Covers hit rows (reserve i) :=
    fun i hi => reserves _ (shift_lt seed (validSlot i hi))
  have disjoint : ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → ∀ x ∈ reserve i, x ∉ reserve j := by
    intro i hi j hj hne
    exact sep _ (shift_lt seed (validSlot i hi)) _ (shift_lt seed (validSlot j hj))
      (fun he => hne (shift_inj_slot (validSlot i hi) (validSlot j hj) he))
  obtain ⟨blocks, lengths, nd, inside, all⟩ :=
    repair_and_pad hit rows pool ids draw reserve m t sizes poolDistinct
      List.nodup_range count validDraw validReserve disjoint hloss arity large budget
  exact ⟨blocks, lengths, nd, inside, word_of_covers complete inside all⟩

end
end EqualUnions.Repair
