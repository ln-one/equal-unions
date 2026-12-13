import EqualUnions.Search
import EqualUnions.Dense

/-!
# From avoidance of prescribed collisions to a legal next question

The posterior retains the input names, even when different inputs have
the same current target. Mapping the posterior to a list of current
targets therefore preserves the multiplicities used in the repair lemma.
-/

namespace EqualUnions.Resolve

open EqualUnions.Questions EqualUnions.Headers EqualUnions.Bridge
open EqualUnions.Repair
open Classical
noncomputable section

variable {X R : Type}

private theorem occurrence (labels : List X) (allX : ∀ x, x ∈ labels)
    (group : List (Replay.Target X)) (current : Replay.Target X → Replay.Target X) (x : X) :
    mass (group.map (fun A => selected labels (current A))) (fun d => bit (x ∈ d)) =
      (group.filter fun A => decide (current A x)).length := by
  induction group with
  | nil => simp [mass]
  | cons A As ih =>
    unfold mass at ih ⊢
    by_cases hx : current A x <;>
      simp only [List.map_cons, List.sum_cons, ih] <;>
      simp [selected, allX x, bit, hx, Nat.add_comm]

/-- Write a packing as disjoint lists of labels, one for each reserve. -/
private theorem reserve_lists {H : Replay.Table R X} {P : Replay.Target X}
    {h : Nat} {C : Fin h → X → Prop} {activeRows : List R} {labels : List X}
    (member : ∀ S : Replay.Target X, ∀ x, x ∈ selected labels S ↔ S x)
    (live : ∀ r, r ∈ activeRows ↔ active (support H) P r)
    (pack : Packing (support H) h P (active (support H) P) C) :
    ∃ res : Nat → List X,
      (∀ i < h, Inside (selected labels P) (res i) ∧
        Covers (fun r x => H r x = true) activeRows (res i)) ∧
      ∀ i < h, ∀ j < h, i ≠ j → ∀ x ∈ res i, x ∉ res j := by
  let hit := fun r x => H r x = true
  let P' := selected labels P
  let res := fun i => if hi : i < h then selected labels (C ⟨i,hi⟩) else []
  have memRes : ∀ i, ∀ hi : i < h, ∀ x, x ∈ res i ↔ C ⟨i,hi⟩ x := by
    intro i hi x
    simpa [res, hi] using member (C ⟨i,hi⟩) x
  have valid : ∀ i < h, Inside P' (res i) ∧ Covers hit activeRows (res i) := by
    intro i hi
    constructor
    · intro x hx
      exact (member P x).mpr (pack.inside ⟨i,hi⟩ x ((memRes i hi x).mp hx))
    · intro r hr
      obtain ⟨x, hx, hx'⟩ := (pack.word ⟨i,hi⟩ r).mpr ((live r).mp hr)
      exact ⟨x, (memRes i hi x).mpr hx, hx'⟩
  have sep : ∀ i < h, ∀ j < h, i ≠ j → ∀ x ∈ res i, x ∉ res j := by
    intro i hi j hj ne x hx hy
    apply ne
    exact congrArg Fin.val (pack.separate ⟨i,hi⟩ ⟨j,hj⟩ x
      ((memRes i hi x).mp hx) ((memRes j hj x).mp hy))
  exact ⟨res, valid, sep⟩

/-- If no label can be queried, every marginal is at most 1/h.
The posterior counts inputs even when their current targets agree. -/
private theorem small_marginals (labels : List X) (allX : ∀ x, x ∈ labels)
    {group : List (Replay.Target X)} {current : Replay.Target X → Replay.Target X}
    {P : Replay.Target X} {h : Nat}
    (inside : ∀ A ∈ group, sub (current A) P)
    (rare : ∀ x, P x → ¬ group.length ≤ h * (group.filter fun A => decide (current A x)).length) :
    let D := group.map fun A => selected labels (current A)
    ∀ x, h * mass D (fun d => bit (x ∈ d)) ≤ D.length := by
  intro D
  intro x
  unfold D
  rw [occurrence labels allX, List.length_map]
  apply Nat.le_of_not_gt
  intro gt
  have px : P x := by
    cases eq : group.filter (fun A => decide (current A x)) with
    | nil =>
      rw [eq, List.length_nil, Nat.mul_zero] at gt
      omega
    | cons A As =>
      have inFilter : A ∈ group.filter (fun B => decide (current B x)) := by
        rw [eq]
        simp
      obtain ⟨ha, present⟩ := List.mem_filter.mp inFilter
      exact inside A ha x (of_decide_eq_true present)
  exact rare x px (Nat.le_of_lt gt)

/-- Every nonempty posterior admits a high-frequency question or a
chargeable discard. The required width is the number of rows hit by a
possible current target. No global upper bound on the table height by w
is imposed. -/
theorem progress (H : Replay.Table R X) (labels : List X) (rows : List R)
    (sizes : List Nat) (m t w : Nat)
    (allX : ∀ x, x ∈ labels) (uniq : labels.Nodup) (allR : ∀ r, r ∈ rows)
    (hm : 0 < m) (ht : 0 < t) (tk : t ≤ sizes.sum) (tw : t ≤ w)
    (width : ∀ S, (selected labels S).length ≤ t → ∃ rs : List R, rs.length ≤ w ∧
      ∀ r, Replay.word H S r → r ∈ rs)
    (arity : sizes.length = m) (big : ∀ u ∈ sizes, 2*t ≤ u)
    (avoid : Avoids H sizes) :
    Search.Progress H (reserves sizes.sum t w) labels t := by
  intro P group current nonempty consistent
  let h := reserves sizes.sum t w
  have scale : 32 * sizes.sum * w ≤ h * (t*t) := by
    rw [Nat.mul_assoc]
    exact (reserves_bounds sizes.sum t w ht tk tw).1
  have hp : 0 < h := by
    have pos : 0 < 32 * sizes.sum * w := Nat.mul_pos
      (Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le ht tk)) (Nat.lt_of_lt_of_le ht tw)
    by_cases hz : h = 0
    · rw [hz, Nat.zero_mul] at scale
      omega
    · omega
  rcases nextStep (support H) h hp P rows allR with ⟨C, pack⟩ | ⟨x, legal⟩
  case inr => exact ⟨x, .inr legal⟩
  apply Classical.byContradiction
  intro stalled
  let hit := fun r x => H r x = true
  let P' := selected labels P
  let D := group.map fun A => selected labels (current A)
  have member : ∀ S : Replay.Target X, ∀ x, x ∈ selected labels S ↔ S x :=
    fun S x => by simp [selected, allX x]
  have marg := small_marginals labels allX (group := group) (current := current)
    (P := P) (h := h) (fun A ha => (consistent A ha).1)
    (fun x px high => stalled ⟨x, .inl ⟨px, high⟩⟩)
  -- A single current target lists every active row.
  have first : ∃ S, S ∈ group := by
    cases group with
    | nil => simp at nonempty
    | cons S rest => exact ⟨S, by simp⟩
  obtain ⟨S, hs⟩ := first
  obtain ⟨rs, hrs, hsrs⟩ := width (current S) (consistent S hs).2.2.2
  let activeRows := rs.filter fun r => decide (active (support H) P r)
  have live : ∀ r, r ∈ activeRows ↔ active (support H) P r := by
    intro r
    constructor
    · intro hr
      exact of_decide_eq_true (List.mem_filter.mp hr).2
    · intro hr
      apply List.mem_filter.mpr
      refine ⟨hsrs r ?_, decide_eq_true hr⟩
      rw [(consistent S hs).2.1]
      exact hr
  have complete : ∀ r, Hit hit r P' → r ∈ activeRows := by
    rintro r ⟨x, hx, hx'⟩
    exact (live r).mpr ⟨x, (member P x).mp hx, hx'⟩
  have small : ∀ d ∈ D, d.Nodup ∧ Inside P' d ∧ t ≤ 2*d.length ∧
      d.length ≤ t ∧ Covers hit activeRows d := by
    intro d hd
    obtain ⟨A, hA, same⟩ := List.mem_map.mp hd
    subst d
    obtain ⟨subP, word, lower, upper⟩ := consistent A hA
    refine ⟨List.Sublist.nodup List.filter_sublist uniq, ?_, lower, upper, ?_⟩
    · intro x hx
      exact (member P x).mpr (subP x ((member _ x).mp hx))
    · intro r hr
      have ok : Replay.word H (current A) r := by
        rw [word]
        exact (live r).mp hr
      obtain ⟨x, hx, hx'⟩ := ok
      exact ⟨x, (member _ x).mpr hx, hx'⟩
  obtain ⟨res, valid, sep⟩ := reserve_lists member live pack
  have size : activeRows.length ≤ w := Nat.le_trans (List.length_filter_le _ _) hrs
  have nd : P'.Nodup := List.Sublist.nodup List.filter_sublist uniq
  have pos : 0 < D.length := by simpa [D] using nonempty
  obtain ⟨blocks, lengths, distinct, _, words⟩ :=
    collision_at_stuck_node hit activeRows P' D res m t w h sizes hm ht tw size scale
      nd complete pos small marg valid sep arity big
  exact avoid ⟨blocks, lengths, distinct, fun r => Hit hit r P', words⟩

end
end EqualUnions.Resolve
