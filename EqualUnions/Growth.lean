import EqualUnions.Counting

/-!
A quantitative last step of the equal-unions bound. Starting with the
integer counting inequality, eliminate all binomial coefficients, the
auxiliary question budget, and the restricted population size. The result
uses powers of 2 throughout, without real logarithms or Stirling's estimate.
-/
namespace EqualUnions.Growth
open EqualUnions.Counting

theorem bin_pos (n j : Nat) (le : j ≤ n) : 0 < bin n j := by
  induction n generalizing j with
  | zero => rw [show j = 0 by omega, bin_zero]; omega
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [bin]
      have := ih j (by omega)
      omega

theorem bin_le (n j : Nat) : bin n j ≤ 2^n := by
  induction n generalizing j with
  | zero => cases j <;> simp [bin]
  | succ n ih =>
    cases j with
    | zero => simpa using Nat.two_pow_pos (n+1)
    | succ j =>
      rw [bin, Nat.pow_succ]
      have := ih j
      have := ih (j+1)
      omega

/-- Compare the two binomial products, cancelling the common factorials. -/
theorem compare_products (N K b a L : Nat) (high : b+a+L ≤ N) (wide : a ≤ K) :
    L^a * (bin N b * bin K a) ≤ K^a * (bin N (b+a) * bin (b+a) a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have prev := ih (by omega) (by omega)
    have factor : L*(K-a) ≤ K*(N-(b+a)) := by
      rw [Nat.mul_comm L]
      exact Nat.mul_le_mul (by omega) (by omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a+1 by omega)
    rw [Nat.pow_succ, Nat.pow_succ, ← Nat.add_assoc]
    calc
      (a+1) * (L^a * L * (bin N b * bin K (a+1))) =
          (L^a * (bin N b * bin K a)) * (L*(K-a)) := by
            rw [show (a+1) * (L^a * L * (bin N b * bin K (a+1))) =
                  L^a * L * bin N b * ((a+1)*bin K (a+1)) by ac_rfl,
                same_row K a (by omega)]
            ac_rfl
      _ ≤ (K^a * (bin N (b+a) * bin (b+a) a)) * (K*(N-(b+a))) :=
        Nat.mul_le_mul prev factor
      _ = (a+1) * (K^a * K * (bin N (b+a+1) * bin (b+a+1) (a+1))) := by
            rw [show (a+1) * (K^a * K * (bin N (b+a+1) * bin (b+a+1) (a+1))) =
                 K^a * K * bin N (b+a+1) * ((a+1) * bin (b+a+1) (a+1)) by ac_rfl,
                step (b+a) a,
                show K^a * K * bin N (b+a+1) * ((b+a+1)*bin (b+a) a) =
                  K^a * K * ((b+a+1)*bin N (b+a+1)) * bin (b+a) a by ac_rfl,
                same_row N (b+a) (by omega)]
            ac_rfl

/-- Absorb the question overhead without using any real-valued estimates. -/
theorem absorb (q t a : Nat) (ht : 0 < t) (ha : a ≤ t) :
    q^a ≤ 2^q * t^a := by
  have two (z : Nat) : z+1 ≤ 2^z := by
    induction z with
    | zero => simp
    | succ z ih => rw [Nat.pow_succ]; omega
  have one : q ≤ 2^(q/t) * t := by
    have rem := Nat.mod_lt q ht
    have decomp := Nat.mod_add_div q t
    calc
      q ≤ (q/t+1)*t := by rw [Nat.succ_mul, Nat.mul_comm]; omega
      _ ≤ _ := Nat.mul_le_mul_right t (two _)
  have expo : (q/t)*a ≤ q := Nat.le_trans (Nat.mul_le_mul_left _ ha) (Nat.div_mul_le_self q t)
  calc
    q^a ≤ (2^(q/t) * t)^a := Nat.pow_le_pow_left one _
    _ = 2^(q/t*a) * t^a := by rw [Nat.mul_pow, Nat.pow_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) expo)

theorem questions_cost (q k J t a : Nat) (ht : 0 < t) (tq : t ≤ q)
    (atmost : a ≤ t) (budget : J * (t * t) ≤ 132 * k * (q * q)) :
    (k+J)^a ≤ 2^(10*q) * k^a := by
  have comp := Nat.mul_le_mul_left k (Nat.mul_le_mul tq tq)
  have small : (k+J)*(t*t) ≤ 2^8 * k * (q*q) := by
    rw [Nat.add_mul]
    rw [Nat.mul_assoc 132] at budget
    rw [Nat.mul_assoc]
    omega
  have loss := absorb q t a ht atmost
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t^a*t^a from
      Nat.mul_pos (Nat.pow_pos ht) (Nat.pow_pos ht))
  calc
    (k+J)^a * (t^a*t^a) = ((k+J)*(t*t))^a := by simp only [Nat.mul_pow]
    _ ≤ (2^8*k*(q*q))^a := Nat.pow_le_pow_left small _
    _ = 2^(8*a)*k^a*(q^a*q^a) := by simp only [Nat.mul_pow, Nat.pow_mul]
    _ ≤ 2^(8*q)*k^a*((2^q*t^a)*(2^q*t^a)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left 8 (by omega)))) (Nat.mul_le_mul loss loss)
    _ = 2^(10*q)*k^a*(t^a*t^a) := by
        rw [show 10*q = 8*q+q+q by omega, Nat.pow_add, Nat.pow_add]
        ac_rfl

theorem count_to_power (N k t q J E : Nat) (ht : 0 < t) (tk : t ≤ k)
    (tq : t ≤ q) (fit : 2*t ≤ N)
    (budget : J * (t*t) ≤ 132*k*(q*q))
    (count : bin N t ≤ 2^E * (bin N (t-t/2) * bin (k+J) (t/2))) :
    N^(t/2) ≤ 2^(E+12*q) * k^(t/2) := by
  let a := t/2
  let b := t-a
  have comp := compare_products N (k+J) b a (N-t)
    (by unfold b a; omega) (by unfold a; omega)
  rw [show b+a=t by unfold b a; omega] at comp
  have bound := questions_cost q k J t a ht tq (by unfold a; omega) budget
  have be : bin t a ≤ 2^q :=
    Nat.le_trans (bin_le t a) (Nat.pow_le_pow_right (by decide) tq)
  have half : N^a ≤ 2^q * (N-t)^a := by
    calc
      N^a ≤ (2*(N-t))^a := Nat.pow_le_pow_left (by omega) _
      _ = 2^a * (N-t)^a := Nat.mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by unfold a; omega))
  apply Nat.le_of_mul_le_mul_right _ (bin_pos N t (by omega))
  calc
    N^a * bin N t ≤ (2^q*(N-t)^a) * (2^E * (bin N b * bin (k+J) a)) :=
      Nat.mul_le_mul half count
    _ = (2^q*2^E) * ((N-t)^a * (bin N b * bin (k+J) a)) := by ac_rfl
    _ ≤ (2^q*2^E) * ((k+J)^a * (bin N t * bin t a)) := Nat.mul_le_mul_left _ comp
    _ ≤ (2^q*2^E) * ((2^(10*q)*k^a) * (bin N t * 2^q)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul bound (Nat.mul_le_mul_left _ be))
    _ = 2^(E+12*q) * k^a * bin N t := by
      rw [show E+12*q = E+q+10*q+q by omega, Nat.pow_add, Nat.pow_add, Nat.pow_add]
      ac_rfl

/-- In the notation of the paper, 300q pays for the two factors of 2,
the 201q bits of count data and the factor of at most 2^(96q+a) in
the witness comparison. This version is for u ≥ 4 and n > 2k. -/
theorem growth (n N k u t q J : Nat) (hk : 0 < k) (kn : k ≤ n)
    (hu : 4 ≤ u) (half : t = u/2) (tk : t ≤ k) (tq : t ≤ q)
    (fit : 2*t ≤ N) (population : n^7 * k ≤ N^8)
    (budget : J * (t*t) ≤ 132*k*(q*q))
    (count : bin N t ≤ 2^(261*q) * (bin N (t-t/2) * bin (k+J) (t/2))) :
    n^u ≤ 2^(2184*q) * k^u := by
  let a := t/2
  have core := count_to_power N k t q J (261*q) (by omega) tk tq fit budget count
  have expo : 7*a-u+u=7*a := by unfold a; omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 8*a-u) hk)
  calc
    n^u * k^(8*a-u) = n^u * (k^(7*a-u)*k^a) := by
      rw [← Nat.pow_add, show 7*a-u+a = 8*a-u by omega]
    _ ≤ n^u * (n^(7*a-u)*k^a) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left kn _))
    _ = (n^7*k)^a := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm u, expo, Nat.mul_pow, Nat.pow_mul]
    _ ≤ (N^8)^a := Nat.pow_le_pow_left population _
    _ = (N^a)^8 := by rw [← Nat.pow_mul, Nat.mul_comm 8, Nat.pow_mul]
    _ ≤ (2^(261*q+12*q)*k^a)^8 := Nat.pow_le_pow_left core _
    _ = 2^(2184*q) * k^u * k^(8*a-u) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add,
        show (261*q+12*q)*8 = 2184*q by omega, show u+(8*a-u) = a*8 by omega]

end EqualUnions.Growth

namespace EqualUnions.Growth
open EqualUnions.Counting

theorem larger {n N : Nat} (le : n ≤ N) (k : Nat) : bin n k ≤ bin N k := by
  have step' (m : Nat) : bin m k ≤ bin (m+1) k := by
    cases k with
    | zero => simp
    | succ k => rw [pascal]; omega
  suffices h : ∀ d : Nat, bin n k ≤ bin (n+d) k by
    simpa [Nat.add_sub_of_le le] using h (N-n)
  intro d
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans ih (step' _)

theorem dyadic (k d : Nat) (pos : 0 < k) :
    bin (2^d * (2*k)) k ≤ 2^((2+2*d)*k) := by
  induction d with
  | zero => simpa using bin_le (2*k) k
  | succ d ih =>
    let s := 2^d * (2*k)
    have fit : 2*k ≤ s := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have step' := compare_bin (2*s) s k fit (by omega)
    have dbl : bin (2*s) k ≤ (2^2)^k * bin s k := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < s^k from Nat.pow_pos (by omega))
      rw [Nat.mul_assoc 2 2 s |>.symm, Nat.mul_comm (2*2), Nat.mul_pow s (2*2) k] at step'
      rw [← Nat.mul_assoc (s^k) ((2^2)^k)]
      exact step'
    rw [show 2^(d+1) * (2*k) = 2*s by
          unfold s; rw [Nat.pow_succ]; ac_rfl]
    refine Nat.le_trans dbl ?_
    calc
      _ ≤ (2^2)^k * 2^((2+2*d)*k) := Nat.mul_le_mul_left _ ih
      _ = _ := by
        rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.add_mul,
          show 2+(2+2*d) = 2+2*(d+1) by omega]

theorem challenge_count (n k d : Nat) (bound : n ≤ 2^d * k) :
    bin n k * 2^k ≤ 2^(k*(3+2*d)) := by
  by_cases hz : k = 0
  · simp [hz]
  have mono := larger (Nat.le_trans bound (Nat.mul_le_mul_left (2^d)
    (show k ≤ 2*k by omega))) k
  calc
    bin n k * 2^k ≤ 2^((2+2*d)*k) * 2^k :=
      Nat.mul_le_mul_right _ (Nat.le_trans mono (dyadic k d (by omega)))
    _ = _ := by
      rw [← Nat.pow_add, ← Nat.succ_mul, Nat.mul_comm _ k,
         show (2+2*d).succ = 3+2*d by omega]

end EqualUnions.Growth
