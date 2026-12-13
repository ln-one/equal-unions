import EqualUnions.RepairCovers
import EqualUnions.Sums

/-!
# Bounding the total loss by witness deletions

A row can be missed only if its designated witness is erased.
The two inequalities in `exists_small_loss` bound the probability
of sharing that witness and of setting it aside. Only pairwise
estimates enter the sum. Repeated draws keep their multiplicities.
-/

namespace EqualUnions.Repair

open Classical
noncomputable section

universe u v w z
variable {α : Type u} {ρ : Type v} {ι : Type w} {Ω : Type z}

def bit (p : Prop) : Nat := if p then 1 else 0

/-- Charge a missed row to any index sharing its designated witness or
reserving that witness. -/
private theorem loss_charge (hit : ρ → α → Prop) (rows : List ρ)
    (ids : List ι) (draw reserve : ι → List α) (i : ι) (wit : ρ → α)
    (hw : ∀ r ∈ rows, wit r ∈ draw i ∧ hit r (wit r)) :
    loss hit rows ids draw reserve i ≤
      total rows (fun r => total ids (fun j =>
        bit (j ≠ i ∧ wit r ∈ draw j) + bit (wit r ∈ reserve j))) := by
  apply Nat.le_trans (loss_le_witness_deletions hit rows ids draw reserve i wit
    (fun r hr => (hw r hr).2))
  rw [← total_indicator]
  apply total_mono
  intro r hr
  by_cases h : wit r ∈ survivors ids draw reserve i
  · simp [h]
  · have bad : ¬ Safe ids draw reserve i (wit r) :=
      fun hs => h (mem_survivors.mpr ⟨(hw r hr).1, hs⟩)
    let cost := fun j => bit (j ≠ i ∧ wit r ∈ draw j) + bit (wit r ∈ reserve j)
    rw [if_pos h]
    change 1 ≤ total ids cost
    apply Nat.le_of_not_gt
    intro lt
    apply bad
    intro j hj
    have hc : cost j ≤ total ids cost := le_total cost hj
    have hz : cost j = 0 := by omega
    constructor
    · intro hm
      apply Classical.byContradiction
      intro hne
      simp [cost, bit, hm, hne] at hz
    · intro hm
      simp [cost, bit, hm] at hz

/-- Pairwise witness exposures suffice. The two hypotheses giving event
counts are separately supplied by the finite product argument below. -/
theorem exists_small_loss {hit : ρ → α → Prop} {rows : List ρ}
    {ids : List ι} {samples : List Ω} {draw reserve : Ω → ι → List α}
    {wit : Ω → ι → ρ → α} {h m t : Nat}
    (nonempty : 0 < samples.length) (count : ids.length = 2 * m)
    (hw : ∀ o ∈ samples, ∀ i ∈ ids, ∀ r ∈ rows,
        wit o i r ∈ draw o i ∧ hit r (wit o i r))
    (share : ∀ i ∈ ids, ∀ r ∈ rows, ∀ j ∈ ids,
      h * total samples (fun o => bit (j ≠ i ∧ wit o i r ∈ draw o j)) ≤ samples.length)
    (reserved : ∀ i ∈ ids, ∀ r ∈ rows, ∀ j ∈ ids,
      h * total samples (fun o => bit (wit o i r ∈ reserve o j)) ≤ samples.length)
    (slack : (2*m) * (rows.length * ((2*m) * 2)) < h * (m*t)) :
    ∃ o ∈ samples, (ids.map (loss hit rows ids (draw o) (reserve o))).sum < m*t := by
  let cost := fun o i r j => bit (j ≠ i ∧ wit o i r ∈ draw o j) + bit (wit o i r ∈ reserve o j)
  have pair : ∀ i ∈ ids, ∀ r ∈ rows, ∀ j ∈ ids,
      h * total samples (fun o => cost o i r j) ≤ 2 * samples.length := by
    intro i hi r hr j hj
    unfold cost
    rw [total_add, Nat.mul_add, Nat.two_mul]
    exact Nat.add_le_add (share i hi r hr j hj) (reserved i hi r hr j hj)
  let losses := fun o => loss hit rows ids (draw o) (reserve o)
  have perDraw : ∀ i ∈ ids,
      h * total samples (fun o => losses o i) ≤
        rows.length * (ids.length * (2 * samples.length)) := by
    intro i hi
    have point : ∀ o ∈ samples, losses o i ≤
        total rows (fun r => total ids (cost o i r)) := by
      intro o ho
      exact loss_charge hit rows ids (draw o) (reserve o) i (wit o i) (hw o ho i hi)
    apply Nat.le_trans (Nat.mul_le_mul_left h (total_mono point))
    apply total_le_columns (fun o r => total ids (cost o i r))
    intro r hr
    exact total_le_columns (fun o j => cost o i r j) (pair i hi r hr)
  have upper := total_le_columns losses perDraw
  apply Classical.byContradiction
  intro bad
  have lower : ∀ o ∈ samples, m*t ≤ total ids (losses o) := by
    intro o ho
    exact Nat.le_of_not_gt (fun hlt => bad ⟨o, ho, hlt⟩)
  have lower' := Nat.mul_le_mul_left h (total_mono lower)
  rw [total_const] at lower'
  have impossible := Nat.le_trans lower' upper
  rw [count] at impossible
  have strict := Nat.mul_lt_mul_of_pos_right slack nonempty
  exact Nat.not_lt_of_ge impossible (by
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using strict)

/-- The paper's h = ceil(32 k w/t²) suffices with slack. -/
theorem numerical_slack {m t k w h rowCount : Nat}
    (hm : 0 < m) (ht : 0 < t) (hw : 0 < w)
    (rows : rowCount ≤ w) (room : 2*m*t ≤ k) (scale : 32*k*w ≤ h*(t*t)) :
    (2*m) * (rowCount * ((2*m) * 2)) < h * (m*t) := by
  have h1 := Nat.le_trans (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 32 room)) scale
  have h2 : 64 * (m*w) * t ≤ h*t*t := by
    simpa only [show (64 : Nat) = 32*2 by rfl, Nat.mul_comm,
      Nat.mul_left_comm, Nat.mul_assoc] using h1
  have h3 := Nat.le_of_mul_le_mul_right h2 ht
  have h4 := Nat.mul_le_mul_left m rows
  have hp := Nat.mul_pos hm hw
  have h5 : 8 * (m*rowCount) < h*t := by omega
  have h6 := Nat.mul_lt_mul_of_pos_left h5 hm
  simpa only [show (8 : Nat) = 2*2*2 by rfl, Nat.mul_assoc, Nat.mul_comm,
    Nat.mul_left_comm] using h6

end
end EqualUnions.Repair
