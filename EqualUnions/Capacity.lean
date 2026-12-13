import EqualUnions.Disjoint

/-!
# Exponential growth at a fixed number of rows

Here the row count is fixed. The conclusion is stated as integer powers,
so it needs neither a real logarithm nor a choice of limiting convention.
-/

namespace EqualUnions.Disjoint
open EqualUnions.Population

theorem extend {n r p q : Nat} (h : existsTable n r p) (le : p ≤ q) :
    existsTable n r q := by
  obtain ⟨H, ok⟩ := h
  let K : Fin q → Fin n → Bool := fun i x =>
    if hi : i.val < p then H ⟨i.val,hi⟩ x else false
  refine ⟨K, ?_⟩
  intro A B nd ap ar bp br collide
  apply ok A B nd ap ar bp br
  intro i
  have claim := collide ⟨i.val, Nat.lt_of_lt_of_le i.isLt le⟩
  simpa only [EqualUnions.Repair.Hit, K, dif_pos i.isLt] using claim

/-- Every feasible code, including one with fewer than r labels. -/
theorem all_upper {n r q : Nat} (pos : 0 < r) (size : 4*r*r ≤ q)
    (h : existsTable n r q) : n^r ≤ 2^(2185*q) := by
  have cost : (4*r)^r ≤ 2^q := by
    have tmp := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=4*r))) r
    rw [← Nat.pow_mul] at tmp
    exact Nat.le_trans tmp (Nat.pow_le_pow_right (by decide) size)
  by_cases small : n ≤ 4*r
  · exact Nat.le_trans (Nat.pow_le_pow_left small r)
      (Nat.le_trans cost (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨H, ok⟩ := h
  have init := power H pos (by omega) ok
  have less := Nat.le_trans (Nat.pow_le_pow_left (by omega : 2*r ≤ 4*r) r) cost
  have finish := Nat.le_trans init (Nat.mul_le_mul_left _ less)
  rwa [← Nat.pow_add, show 2184*q+q = 2185*q by omega] at finish

/-- A construction at every sufficiently large row count. -/
theorem all_lower (r q : Nat) (pos : 0 < r) (size : 262144*r ≤ q) :
    ∃ n, existsTable n r q ∧ 2^q ≤ n^(393216*r) := by
  let d := 131072*r
  have dp : 0 < d := by unfold d; omega
  have big : 2 ≤ q/d := (Nat.le_div_iff_mul_le dp).mpr (by unfold d; omega)
  let t := q/d - 1
  have tp : 1 ≤ t := by unfold t; omega
  have index : q/d = 1+t := by unfold t; omega
  have bound : (1+t)*d ≤ q := by rw [← index]; exact Nat.div_mul_le_self q d
  have high : q < (q/d + 1)*d := (Nat.div_lt_iff_lt_mul dp).mp (by omega)
  have step : q ≤ t*(393216*r) := by
    have aux : q/d+1 ≤ t*3 := by omega
    have more := Nat.le_trans (Nat.le_of_lt high) (Nat.mul_le_mul_right d aux)
    rw [Nat.mul_assoc, show 3*d = 393216*r by unfold d; omega] at more
    exact more
  let n := 2^t*r
  have pow : 2 ≤ 2^t := by
    simpa using (Nat.pow_le_pow_right (n:=2) (by decide) tp)
  have fits : r ≤ n := by
    simpa [n] using Nat.mul_le_mul_right r (show 1 ≤ 2^t by omega)
  have large : 2^t ≤ n := by
    simpa [n] using Nat.mul_le_mul_left (2^t) (show 1 ≤ r by omega)
  have eq : level n r = t := by
    unfold level n
    rw [Nat.mul_div_cancel _ pos, Nat.log2_two_pow]
  obtain ⟨p, opt, _, upper⟩ := optimal n r (by omega) pos fits
  have available : p ≤ q := by
    rw [eq] at upper
    apply Nat.le_trans upper
    rw [← Nat.mul_assoc, Nat.mul_comm (131072*r)]
    exact bound
  refine ⟨n, extend opt.1 available, ?_⟩
  have low := Nat.pow_le_pow_right (n:=2) (by decide) step
  rw [Nat.pow_mul] at low
  exact Nat.le_trans low (Nat.pow_le_pow_left large _)

end EqualUnions.Disjoint

namespace EqualUnions.Disjoint

/-- Distinct labels actually give distinct binary columns for r ≥ 1. -/
theorem columns {n r q : Nat} (H : Fin q → Fin n → Bool) (pos : 0 < r)
    (ok : Superimposed H r) {x y : Fin n} (same : ∀ i, H i x = H i y) : x = y := by
  apply Classical.byContradiction
  intro ne
  apply ok [x] [y] (by simp [ne]) (by simp) (by simpa using pos)
    (by simp) (by simpa using pos)
  intro i
  simp [EqualUnions.Repair.Hit, same i]

/-- For every r and every q past an explicit threshold, a largest code
exists. Its size M satisfies q ≤ 393216 r log₂(M) and r log₂(M) ≤ 2185 q,
stated without real arithmetic. -/
theorem capacity (r q : Nat) (pos : 0 < r) (len : 262144*r ≤ q) (slack : 4*r*r ≤ q) :
    ∃ M, existsTable M r q ∧ (∀ n, existsTable n r q → n ≤ M) ∧
      2^q ≤ M^(393216*r) ∧ M^r ≤ 2^(2185*q) := by
  let K := 2^(2185*q)
  have bounded (n : Nat) (h : existsTable n r q) : n ≤ K :=
    Nat.le_trans (Nat.le_pow pos) (all_upper pos slack h)
  let P := fun t => ∃ n, existsTable n r q ∧ K-n = t
  obtain ⟨m,h,lo⟩ := all_lower r q pos len
  obtain ⟨t, ⟨M, code, eq⟩, minimal⟩ := EqualUnions.least P (K-m) ⟨m,h,rfl⟩
  have best (n : Nat) (hn : existsTable n r q) : n ≤ M := by
    have a := bounded n hn
    have b := minimal (K-n) ⟨n,hn,rfl⟩
    omega
  exact ⟨M, code, best, Nat.le_trans lo (Nat.pow_le_pow_left (best m h) _),
    all_upper pos slack code⟩

end EqualUnions.Disjoint
