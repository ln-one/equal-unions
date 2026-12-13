import EqualUnions.RepairCovers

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

universe u v w
variable {α : Type u} {ρ : Type v} {ι : Type w}

universe z
variable {X : Type u} {Y : Type v} {Ω : Type z}

/-- Repeated entries in a sample list represent multiplicities. -/
def mass (xs : List X) (f : X → Nat) : Nat := (xs.map f).sum

def bit (p : Prop) : Nat := if p then 1 else 0

theorem mass_nil (f : X → Nat) : mass [] f = 0 := rfl

theorem mass_cons (x : X) (xs : List X) (f : X → Nat) :
    mass (x :: xs) f = f x + mass xs f := by simp [mass]

attribute [local simp] mass_nil mass_cons

theorem mass_const (xs : List X) (k : Nat) :
    mass xs (fun _ => k) = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem mass_le {xs : List X} {f g : X → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : mass xs f ≤ mass xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [mass_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem mass_add (xs : List X) (f g : X → Nat) :
    mass xs (fun x => f x + g x) = mass xs f + mass xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [mass_cons, ih]
    omega

theorem mass_swap (xs : List X) (ys : List Y) (f : X → Y → Nat) :
    mass xs (fun x => mass ys (f x)) =
    mass ys (fun y => mass xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [mass_const]
  | cons x xs ih =>
    simp only [mass_cons, mass_add, ih]

theorem mass_le_columns {xs : List X} {ys : List Y} (f : X → Y → Nat)
    {h limit : Nat} (bound : ∀ y ∈ ys, h * mass xs (fun x => f x y) ≤ limit) :
    h * mass xs (fun x => mass ys (f x)) ≤ ys.length * limit := by
  induction ys with
  | nil => simp [mass_const]
  | cons y ys ih =>
    have hh := bound y (by simp)
    have ht := ih (fun i hi => bound i (List.mem_cons_of_mem _ hi))
    simp only [mass_cons, mass_add, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    omega

private theorem mass_term {xs : List X} {x : X} (f : X → Nat) (hx : x ∈ xs) :
    f x ≤ mass xs f := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [mass_cons]
    rcases List.mem_cons.mp hx with he | hm
    · subst x
      omega
    · have h := ih hm
      omega

private theorem filter_length (xs : List X) (p : X → Prop) [DecidablePred p] :
    (xs.filter fun x => decide (p x)).length = mass xs (fun x => bit (p x)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : p x <;> simp [hx, ih, bit, Nat.add_comm]

/-- Charge a missed row to any index sharing its designated witness or
reserving that witness. -/
private theorem loss_charge (hit : ρ → α → Prop) (rows : List ρ)
    (ids : List ι) (draw reserve : ι → List α) (i : ι) (wit : ρ → α)
    (hw : ∀ r ∈ rows, wit r ∈ draw i ∧ hit r (wit r)) :
    loss hit rows ids draw reserve i ≤
      mass rows (fun r => mass ids (fun j =>
        bit (j ≠ i ∧ wit r ∈ draw j) + bit (wit r ∈ reserve j))) := by
  apply Nat.le_trans (loss_le_witness_deletions hit rows ids draw reserve i wit
    (fun r hr => (hw r hr).2))
  rw [filter_length]
  apply mass_le
  intro r hr
  by_cases h : wit r ∈ survivors ids draw reserve i
  · simp [bit, h]
  · have bad : ¬ Safe ids draw reserve i (wit r) :=
      fun hs => h (mem_survivors.mpr ⟨(hw r hr).1, hs⟩)
    let cost := fun j => bit (j ≠ i ∧ wit r ∈ draw j) + bit (wit r ∈ reserve j)
    change bit _ ≤ mass ids cost
    apply Nat.le_of_not_gt
    intro lt
    apply bad
    intro j hj
    have hc : cost j ≤ mass ids cost := mass_term cost hj
    have one : bit (wit r ∉ survivors ids draw reserve i) = 1 := by simp [bit, h]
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
theorem exists_small_loss (hit : ρ → α → Prop) (rows : List ρ)
    (ids : List ι) (samples : List Ω) (draw reserve : Ω → ι → List α)
    (wit : Ω → ι → ρ → α) (h m t : Nat)
    (nonempty : 0 < samples.length) (count : ids.length = 2 * m)
    (hw : ∀ o ∈ samples, ∀ i ∈ ids, ∀ r ∈ rows,
        wit o i r ∈ draw o i ∧ hit r (wit o i r))
    (share : ∀ i ∈ ids, ∀ r ∈ rows, ∀ j ∈ ids,
      h * mass samples (fun o => bit (j ≠ i ∧ wit o i r ∈ draw o j)) ≤ samples.length)
    (reserved : ∀ i ∈ ids, ∀ r ∈ rows, ∀ j ∈ ids,
      h * mass samples (fun o => bit (wit o i r ∈ reserve o j)) ≤ samples.length)
    (slack : (2*m) * (rows.length * ((2*m) * 2)) < h * (m*t)) :
    ∃ o ∈ samples, (ids.map (loss hit rows ids (draw o) (reserve o))).sum < m*t := by
  let cost := fun o i r j => bit (j ≠ i ∧ wit o i r ∈ draw o j) + bit (wit o i r ∈ reserve o j)
  have pair : ∀ i ∈ ids, ∀ r ∈ rows, ∀ j ∈ ids,
      h * mass samples (fun o => cost o i r j) ≤ 2 * samples.length := by
    intro i hi r hr j hj
    unfold cost
    rw [mass_add, Nat.mul_add, Nat.two_mul]
    exact Nat.add_le_add (share i hi r hr j hj) (reserved i hi r hr j hj)
  let losses := fun o => loss hit rows ids (draw o) (reserve o)
  have perDraw : ∀ i ∈ ids,
      h * mass samples (fun o => losses o i) ≤
        rows.length * (ids.length * (2 * samples.length)) := by
    intro i hi
    have point : ∀ o ∈ samples, losses o i ≤
        mass rows (fun r => mass ids (cost o i r)) := by
      intro o ho
      exact loss_charge hit rows ids (draw o) (reserve o) i (wit o i) (hw o ho i hi)
    apply Nat.le_trans (Nat.mul_le_mul_left h (mass_le point))
    apply mass_le_columns (fun o r => mass ids (cost o i r))
    intro r hr
    exact mass_le_columns (fun o j => cost o i r j) (pair i hi r hr)
  have total := mass_le_columns losses perDraw
  apply Classical.byContradiction
  intro bad
  have lower : ∀ o ∈ samples, m*t ≤ mass ids (losses o) := by
    intro o ho
    exact Nat.le_of_not_gt (fun hlt => bad ⟨o, ho, hlt⟩)
  have lower' := Nat.mul_le_mul_left h (mass_le lower)
  rw [mass_const] at lower'
  have impossible := Nat.le_trans lower' total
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
