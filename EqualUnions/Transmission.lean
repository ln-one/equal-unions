import EqualUnions.Main
import EqualUnions.Slots

/-!
# Finite bounds for simultaneous transmissions

One useful test on every k-set and complete service on every k-set
have different optima near n = k. The former admits a sharp grouping
bound in the dense range. The latter also costs at least k/d slots.
-/

namespace EqualUnions.Transmission

open EqualUnions.Thin EqualUnions.Population
section
variable {n k d q : Nat}

/-- A table guaranteeing at least one and at most d hits. -/
def One (n k d q : Nat) : Prop := ∃ H : Fin q → Fin n → Bool, Local H k d

/-- A fixed schedule guaranteed to clear each input of exactly k stations. -/
def Exact (n k d q : Nat) : Prop :=
  ∃ slots : List (Fin n → Bool), slots.length = q ∧ Clears slots k d

/-- A fixed schedule guaranteed to clear each input of at most k stations. -/
def All (n k d q : Nat) : Prop :=
  ∃ slots : List (Fin n → Bool), slots.length = q ∧
    ∀ S : List (Fin n), S.Nodup → S.length ≤ k → run d slots S = []

def Optimal (P : Nat → Prop) (q : Nat) : Prop :=
  P q ∧ ∀ p, P p → q ≤ p

def groups (n k d : Nat) := (n-k)/d+1

def order (n k d : Nat) := min (groups n k d) (k/(d+1) * (1+level n k))

theorem All.exact (ok : All n k d q) : Exact n k d q := by
  obtain ⟨slots, len, clear⟩ := ok
  exact ⟨slots, len, fun S unique size => clear S unique (Nat.le_of_eq size)⟩

theorem Exact.one (ok : Exact n k d q) (positive : 0 < k) : One n k d q := by
  obtain ⟨slots, rfl, clear⟩ := ok
  exact ⟨asTable slots, initial_table positive clear⟩

private theorem count_range {X : Type} (xs : List X) (f : X → Nat) (b : Nat)
    (nd : xs.Nodup) (bound : ∀ x ∈ xs, f x < b)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : xs.length ≤ b := by
  have unique : (xs.map f).Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp_of_mem (fun {x y} hx hy ne eq => ne (inj x hx y hy eq)) nd)
  have sub : xs.map f ⊆ List.range b := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact List.mem_range.mpr (bound x hx)
  simpa using Static.subsetLength unique sub

/-- Consecutive groups of at most d labels cover enough stations to
intersect every k-set, with no need to transmit the final k-1 labels. -/
theorem grouped (pos : 0 < d) (kp : 0 < k) (fit : k ≤ n) : One n k d (groups n k d) := by
  let H : Fin (groups n k d) → Fin n → Bool := fun i x => decide (x.val / d = i.val)
  refine ⟨H, ?_⟩
  intro S unique size
  have small : ∃ x ∈ S, x.val ≤ n-k := by
    apply Classical.byContradiction
    intro none
    have lower : ∀ x ∈ S, n-k < x.val := fun x mem =>
      Nat.lt_of_not_ge (fun h => none ⟨x, mem, h⟩)
    have cap : S.length ≤ k-1 := by
      apply count_range S (fun x => x.val-(n-k+1)) _ unique
      · intro x hx
        have := lower x hx
        omega
      · intro x hx y hy eq
        have a := lower x hx
        have b := lower y hy
        exact Fin.ext (by omega)
    omega
  obtain ⟨x, hx, le⟩ := small
  let i : Fin (groups n k d) := ⟨x.val/d, Nat.lt_succ_of_le (Nat.div_le_div_right le)⟩
  refine ⟨i, List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, by simp [H, i]⟩), ?_⟩
  apply count_range _ (fun y => y.val % d) d (unique.filter _)
    (fun _ _ => Nat.mod_lt _ pos)
  intro y hy z hz eq
  have yi : y.val/d = i.val := of_decide_eq_true (List.mem_filter.mp hy).2
  have zi : z.val/d = i.val := of_decide_eq_true (List.mem_filter.mp hz).2
  apply Fin.ext
  exact (Nat.mod_add_div y.val d).symm.trans (by rw [eq, yi, ← zi, Nat.mod_add_div])

theorem achievable (pos : 0 < d) (dk : d < k) (fit : k ≤ n) :
    ∃ q, All n k d q ∧ q*d ≤ 65536*(k*(1+level n k)) := by
  have bound := (level_bounds (by omega : 0 < k) fit).2
  obtain ⟨slots, cost, clears⟩ := Slots.upper (List.finRange n) k d (level n k+1)
    fin_mem (Hash.colors_distinct _) pos dk (by simpa) (by simpa using Nat.le_of_lt bound)
  refine ⟨slots.length, ⟨slots, rfl, clears⟩, Nat.le_trans cost ?_⟩
  rw [Nat.mul_comm 32768 k, Nat.mul_assoc, Nat.mul_left_comm 65536]
  exact Nat.mul_le_mul_left _ (by omega)

theorem necessary (pos : 0 < d) (dk : d < k) (fit : k ≤ n)
    (ok : Exact n k d q) : k*(1+level n k) ≤ 8737*(q*d) := by
  obtain ⟨slots, rfl, done⟩ := ok
  obtain ⟨enough, power⟩ := Thin.schedule (List.finRange n) slots k d
    (Hash.colors_distinct _) fin_mem pos dk (by simpa) done
  rw [List.length_finRange, Nat.mul_assoc 8736] at power
  have kp : 0 < k := by omega
  have bound := Nat.le_trans (Nat.pow_le_pow_left (level_bounds kp fit).1 k) power
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (level n k)] at bound
  have compare := Nat.le_of_mul_le_mul_right bound (Nat.pow_pos kp)
  have logs : k*level n k ≤ 8736*(slots.length*d) := by
    apply Nat.le_of_not_gt
    intro larger
    exact (Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) larger)) compare
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- The two service promises have optimal lengths within absolute
constants of each other. The lower bound already uses only exact k-sets. -/
theorem clearing (n k d : Nat) (pos : 0 < d) (dk : d < k) (fit : k ≤ n) :
    ∃ a b, Optimal (Exact n k d) a ∧ Optimal (All n k d) b ∧ a ≤ b ∧
      k*(1+level n k) ≤ 8737*(a*d) ∧ b*d ≤ 65536*(k*(1+level n k)) := by
  obtain ⟨q, all, cost⟩ := achievable pos dk fit
  obtain ⟨b, every, best⟩ := least (All n k d) q all
  obtain ⟨a, some, first⟩ := least (Exact n k d) b every.exact
  exact ⟨a, b, ⟨some, first⟩, ⟨every, best⟩, first b every.exact,
    necessary pos dk fit some, Nat.le_trans (Nat.mul_le_mul_right d (best q all)) cost⟩

theorem one_lower (pos : 0 < d) (fit : k ≤ n) (dk : d < k)
    (ok : One n k d q) :
    min (k/(d+1)+1) (groups n k d) ≤ q ∧ order n k d ≤ 2185*q := by
  obtain ⟨H, thin⟩ := ok
  obtain ⟨arity, sum, small⟩ := parts_spec k d
  have bound := EqualUnions.lower (n := n) (q := q) (sizes := parts k d)
    (by omega) (Nat.div_pos dk (by omega)) small (by omega) ⟨H, avoids thin _ arity sum⟩
  simpa [order, groups, scale, denseTerm, arity, sum] using bound

/-- For one useful row, the dense cutoff is attained exactly whenever
the grouping cost is at most floor(k/(d+1)) + 1. -/
theorem single (n k d : Nat) (pos : 0 < d) (dk : d < k) (fit : k ≤ n) :
    ∃ q, Optimal (One n k d) q ∧ order n k d ≤ 2185*q ∧ q ≤ 262144*order n k d ∧
      (groups n k d ≤ k/(d+1)+1 → q = groups n k d) := by
  have kp : 0 < k := by omega
  have dense := grouped pos kp fit
  obtain ⟨q, ok, best⟩ := least (One n k d) (groups n k d) dense
  have cost := best _ dense
  obtain ⟨base, log⟩ := one_lower pos fit dk ok
  refine ⟨q, ⟨ok, best⟩, log, ?_, by omega⟩
  obtain ⟨p, all, limit⟩ := achievable pos dk fit
  have low := best p (all.exact.one kp)
  have room : p ≤ 262144*(k/(d+1)*(1+level n k)) := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      p*d ≤ 65536*(k*(1+level n k)) := limit
      _ ≤ 65536*(k/(d+1)*(4*d)*(1+level n k)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Thin.ratio k d pos dk))
      _ = 262144*(k/(d+1)*(1+level n k))*d := by
        rw [show (262144 : Nat) = 65536*4 by decide]
        ac_rfl
  unfold order
  omega

end

end EqualUnions.Transmission
