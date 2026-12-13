import EqualUnions.RepairSampling

/-!
# Why a stalled search produces a collision

Start with `collision_at_stuck_node`. The marginal bound gives enough
room for padding by double counting incidences (`pool_budget`).
The same bound controls erasures in `prescribed_collision`.
The output blocks have the prescribed sizes and a common union.
Their flattened list contains no label twice.
-/

namespace EqualUnions.Repair

open Classical
noncomputable section

universe u v
variable {α : Type u} {ρ : Type v}

variable {X : Type u}

attribute [local simp] mass_nil mass_cons

private theorem mass_perm {xs ys : List X} (hp : xs.Perm ys) (f : X → Nat) :
    mass xs f = mass ys f := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp [Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

private theorem mass_mul (xs : List X) (h : Nat) (f : X → Nat) :
    mass xs (fun x => h * f x) = h * mass xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

private theorem incidence {pool d : List α} (nd : d.Nodup) (sub : Inside pool d) :
    d.length ≤ mass pool (fun x => bit (x ∈ d)) := by
  obtain ⟨rest, hp⟩ := extract nd sub
  rw [mass_perm hp, mass_append]
  have hl : mass d (fun _ => 1) ≤ mass d (fun x => bit (x ∈ d)) :=
    mass_le (fun _ hx => by simp [bit, hx])
  rw [mass_const, Nat.mul_one] at hl
  omega

/-- Double count label occurrences. The posterior is represented exactly
by a list of equiprobable outcomes. A cover can occur more than once. -/
theorem pool_budget (pool : List α) (D : List (List α)) (k t w h : Nat)
    (nonempty : 0 < D.length) (ht : 0 < t) (htw : t ≤ w)
    (scale : 32*k*w ≤ h*(t*t))
    (draws : ∀ d ∈ D, d.Nodup ∧ Inside pool d ∧ t ≤ 2*d.length)
    (marginal : ∀ x, h * mass D (fun d => bit (x ∈ d)) ≤ D.length) :
    k ≤ pool.length := by
  have room : 2*k ≤ h*t := by
    apply Nat.le_of_mul_le_mul_right _ ht
    rw [Nat.mul_assoc h]
    exact Nat.le_trans (Nat.mul_le_mul (by omega : 2*k ≤ 32*k) htw) scale
  let occ := fun d x => bit (x ∈ (d : List α))
  have lower : ∀ d ∈ D, k ≤ h * mass pool (occ d) := by
    intro d hd
    obtain ⟨nd, sub, sz⟩ := draws d hd
    have hl : t ≤ 2 * mass pool (occ d) :=
      Nat.le_trans sz (Nat.mul_le_mul_left 2 (incidence nd sub))
    have hmul := Nat.mul_le_mul_left h hl
    rw [← Nat.mul_assoc, Nat.mul_comm h 2, Nat.mul_assoc] at hmul
    omega
  have upper : h * mass D (fun d => mass pool (occ d)) ≤ pool.length * D.length :=
    mass_le_columns occ (fun x _ => marginal x)
  have bound := mass_le (f := fun _ => k) lower
  rw [mass_const, mass_mul, Nat.mul_comm D.length k] at bound
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans bound upper) nonempty

/-- Local contradiction at a node where the posterior has small marginals
and the active rows have h disjoint covers. Every draw has between t/2 and
t labels. Pool size is derived, not supplied. -/
theorem collision_at_stuck_node (hit : ρ → α → Prop) (rows : List ρ) (pool : List α)
    (D : List (List α)) (R : Nat → List α) (m t w h : Nat) (sizes : List Nat)
    (hm : 0 < m) (ht : 0 < t) (htw : t ≤ w) (hw : rows.length ≤ w)
    (scale : 32 * sizes.sum * w ≤ h * (t * t))
    (poolDistinct : pool.Nodup) (complete : ∀ r, Hit hit r pool → r ∈ rows)
    (drawsExist : 0 < D.length)
    (small : ∀ d ∈ D, d.Nodup ∧ Inside pool d ∧ t ≤ 2*d.length ∧
      d.length ≤ t ∧ Covers hit rows d)
    (marginal : ∀ x, h * mass D (fun d => bit (x ∈ d)) ≤ D.length)
    (reserves : ∀ i < h, Inside pool (R i) ∧ Covers hit rows (R i))
    (sep : ∀ i < h, ∀ j < h, i ≠ j → ∀ x ∈ R i, x ∉ R j)
    (arity : sizes.length = m) (large : ∀ u ∈ sizes, 2*t ≤ u) :
    ∃ blocks : List (List α), blocks.map List.length = sizes ∧
      blocks.flatten.Nodup ∧ Inside pool blocks.flatten ∧
      ∀ b ∈ blocks, ∀ r, Hit hit r b ↔ Hit hit r pool := by
  have available := pool_budget pool D sizes.sum t w h drawsExist ht htw scale
    (fun d hd => ⟨(small d hd).1, (small d hd).2.1, (small d hd).2.2.1⟩) marginal
  exact prescribed_collision hit rows pool D R m t w h sizes hm ht htw hw scale
    poolDistinct complete drawsExist
    (fun d hd => ⟨(small d hd).1, (small d hd).2.1, (small d hd).2.2.2⟩)
    marginal reserves sep arity large available

end
end EqualUnions.Repair
