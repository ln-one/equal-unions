import EqualUnions.Capacity

/-!
# Locally thin families with distinct columns

A schedule that clears every set of at most k stations also clears every
pair. Its first success on a pair distinguishes the two columns. Hence
the same construction pays for local thinness and for distinctness.
-/

namespace EqualUnions.Thin
open Population

def Family (n k q : Nat) : Prop :=
  ∃ H : Fin q → Fin n → Bool, Local H k 1 ∧
    ∀ x y, (∀ i, H i x = H i y) → x = y

variable {n k p q : Nat}

private theorem extend (code : Family n k p) (le : p ≤ q) : Family n k q := by
  obtain ⟨H, thin, distinct⟩ := code
  let K (i : Fin q) := if h : i.val < p then H ⟨i.val, h⟩ else fun _ => false
  have row (i : Fin p) : K (i.castLE le) = H i := by simp [K, i.isLt]
  refine ⟨K, ?_, fun x y eq => distinct x y (fun i => ?_)⟩
  · intro S nd size
    obtain ⟨i, hi⟩ := thin S nd size
    exact ⟨i.castLE le, by rwa [row]⟩
  · rw [← row i]
    exact eq _

private theorem from_schedule (hk : 2 ≤ k) (slots : List (Fin n → Bool))
    (clear : ∀ S, S.Nodup → S.length ≤ k → run 1 slots S = []) :
    Family n k slots.length := by
  have pair := Disjoint.of_slots 1 slots (fun S nd le => clear S nd (by omega))
  exact ⟨asTable slots, initial_table (by omega) (fun S nd eq => clear S nd (Nat.le_of_eq eq)),
    fun _ _ => Disjoint.columns _ (by decide) pair⟩

theorem lower (hk : 2 ≤ k) (long : 131072*k ≤ q) :
    ∃ n, Family n k q ∧ 2^q ≤ n^(196608*k) := by
  let d := 65536*k
  have dp : 0 < d := by unfold d; omega
  have big : 2 ≤ q/d := (Nat.le_div_iff_mul_le dp).mpr (by unfold d; omega)
  let t := q/d - 1
  have idx : 1+t = q/d := by unfold t; omega
  have high : q < (q/d+1)*d := (Nat.div_lt_iff_lt_mul dp).mp (by omega)
  have step : q ≤ t*(196608*k) := by
    have h := Nat.mul_le_mul_right d (show q/d+1 ≤ t*3 by omega)
    rw [Nat.mul_assoc, show 3*d = 196608*k by unfold d; omega] at h
    exact Nat.le_trans (Nat.le_of_lt high) h
  let N := 2^t*k
  have fits : k ≤ N := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos t)
  have bits : level N k = t := by
    unfold level N
    rw [Nat.mul_div_cancel _ (by omega : 0 < k), Nat.log2_two_pow]
  obtain ⟨_, ⟨slots, rfl, clear⟩, cost⟩ :=
    Transmission.achievable (by decide : 0 < 1) hk fits
  have room : slots.length ≤ q := by
    rw [Nat.mul_one, bits, ← Nat.mul_assoc, Nat.mul_comm (65536*k), idx] at cost
    exact Nat.le_trans cost (Nat.div_mul_le_self q d)
  refine ⟨N, extend (from_schedule hk slots clear) room, ?_⟩
  have h := Nat.pow_le_pow_right (n:=2) (by decide) step
  rw [Nat.pow_mul] at h
  exact Nat.le_trans h (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) _)

theorem upper (hk : 2 ≤ k) (long : 2*k*k ≤ q) (code : Family n k q) :
    n^k ≤ 2^(8737*q) := by
  have cost : (2*k)^k ≤ 2^q := by
    have h := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=2*k))) k
    rw [← Nat.pow_mul] at h
    exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) long)
  by_cases fit : 2*k ≤ n
  · obtain ⟨H, thin, _⟩ := code
    have h := sparse H (List.finRange n) (List.finRange q) k 1
      (Hash.colors_distinct _) fin_mem fin_mem (by decide) hk (by simpa using fit) thin
    rw [List.length_finRange, List.length_finRange, Nat.mul_one] at h
    have c := Nat.le_trans (Nat.pow_le_pow_left (by omega : k ≤ 2*k) k) cost
    have b := Nat.le_trans h (Nat.mul_le_mul_left _ c)
    rwa [← Nat.pow_add, show 8736*q+q = 8737*q by omega] at b
  exact Nat.le_trans (Nat.pow_le_pow_left (by omega : n ≤ 2*k) k)
    (Nat.le_trans cost (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The optimum at every sufficiently large height, with both rate bounds. -/
theorem capacity (k q : Nat) (hk : 2 ≤ k) (len : 131072*k ≤ q) (slack : 2*k*k ≤ q) :
    ∃ M, Family M k q ∧ (∀ n, Family n k q → n ≤ M) ∧
      2^q ≤ M^(196608*k) ∧ M^k ≤ 2^(8737*q) := by
  let K := 2^(8737*q)
  have cap (n) (h : Family n k q) : n ≤ K :=
    Nat.le_trans (Nat.le_pow (by omega : 0 < k)) (upper hk slack h)
  obtain ⟨m, h, lo⟩ := lower hk len
  obtain ⟨_, ⟨M, code, rfl⟩, opt⟩ := least (fun t => ∃ n, Family n k q ∧ K-n = t)
    (K-m) ⟨m,h,rfl⟩
  have best (n) (hn : Family n k q) : n ≤ M := by
    have := cap n hn
    have := opt (K-n) ⟨n,hn,rfl⟩
    omega
  exact ⟨M, code, best, Nat.le_trans lo (Nat.pow_le_pow_left (best m h) _), upper hk slack code⟩

end EqualUnions.Thin
