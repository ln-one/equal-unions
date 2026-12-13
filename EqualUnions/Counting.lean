import Std

/-!
The cancellation in the equal-unions argument. We work over natural
numbers, using the Pascal recurrence for the binomial coefficients.
No asymptotic or real-valued estimate is hidden in a definition.
-/

namespace EqualUnions.Counting

/-- Pascal's recurrence, allowing the second argument to exceed the first. -/
def bin : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, j+1 => bin n j + bin n (j+1)

@[simp] theorem bin_zero (n : Nat) : bin n 0 = 1 := by
  cases n <;> rfl

theorem pascal (n j : Nat) : bin (n+1) (j+1) = bin n j + bin n (j+1) := rfl

theorem step (n j : Nat) : (j+1)*bin (n+1) (j+1) = (n+1)*bin n j := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp [bin]
  | succ n ih =>
    cases j with
    | zero =>
      rw [pascal (n+1) 0, Nat.one_mul, bin_zero, Nat.mul_one]
      have aux := ih 0
      rw [Nat.one_mul, bin_zero, Nat.mul_one] at aux
      omega
    | succ j =>
      rw [pascal (n+1) (j+1), Nat.mul_add, Nat.succ_mul (j+1) (bin (n+1) (j+1)),
          ih j, ih (j+1), Nat.succ_mul (n+1) (bin (n+1) (j+1)),
          pascal n j, Nat.mul_add]
      omega

theorem same_row (n j : Nat) (hj : j < n) :
    (j+1)*bin n (j+1) = (n-j)*bin n j := by
  cases n with
  | zero => omega
  | succ n =>
    cases j with
    | zero => simpa using step n 0
    | succ j =>
      rw [step n (j+1), pascal n j]
      have aux := step n j
      have rec0 : (n+1)*bin n (j+1) = (n-j)*bin n (j+1) + (j+1)*bin n (j+1) := by
        rw [← Nat.add_mul, show n-j+(j+1) = n+1 by omega]
      have rec1 : (j+1)*bin n (j+1) = (n-j)*bin n j := by
        rw [pascal n j, Nat.mul_add] at aux
        have eq : (n+1)*bin n j = (n-j)*bin n j + (j+1)*bin n j := by
          rw [← Nat.add_mul, show n-j+(j+1) = n+1 by omega]
        omega
      rw [rec0, rec1, show n+1-(j+1) = n-j by omega, Nat.mul_add]
      omega

/-- Integer version of the product comparison used in the proof. -/
theorem compare_bin (N k z : Nat) (hk : 2*z ≤ k) (hN : k ≤ N) :
    k^z * bin N z ≤ (2*N)^z * bin k z := by
  induction z with
  | zero => simp
  | succ z ih =>
    have hz : z < k := by omega
    have prev := ih (by omega)
    have factor : k * (N-z) ≤ 2*N * (k-z) := by
      calc k * (N-z) ≤ k*N := Nat.mul_le_mul_left k (by omega)
           _ ≤ (2*(k-z))*N := Nat.mul_le_mul_right N (by omega)
           _ = 2*N*(k-z) := by ac_rfl
    apply Nat.le_of_mul_le_mul_left _ (show 0 < z+1 by omega)
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      (z+1) * (k^z*k*bin N (z+1))
          = (k^z*bin N z) * (k*(N-z)) := by
              rw [show (z+1)*(k^z*k*bin N (z+1)) = k^z*k*((z+1)*bin N (z+1)) by ac_rfl,
                  same_row N z (by omega)]
              ac_rfl
      _ ≤ ((2*N)^z*bin k z) * (2*N*(k-z)) := Nat.mul_le_mul prev factor
      _ = (z+1) * ((2*N)^z*(2*N)*bin k (z+1)) := by
              rw [show (z+1)*((2*N)^z*(2*N)*bin k (z+1)) =
                    (2*N)^z*(2*N)*((z+1)*bin k (z+1)) by ac_rfl, same_row k z hz]
              ac_rfl

/-- Sum f(z) g(a-z) for z=0,...,a by peeling the first term. -/
def convolution (f g : Nat → Nat) : Nat → Nat
  | 0 => f 0 * g 0
  | a+1 => f 0 * g (a+1) + convolution (fun z => f (z+1)) g a

theorem conv_add (f h g : Nat → Nat) (a : Nat) :
    convolution (fun z => f z + h z) g a =
      convolution f g a + convolution h g a := by
  induction a generalizing f h with
  | zero => simp [convolution, Nat.add_mul]
  | succ a ih =>
    simp only [convolution]
    rw [Nat.add_mul,
        ih (fun z => f (z+1)) (fun z => h (z+1))]
    omega

theorem conv_zero (g : Nat → Nat) (a : Nat) :
    convolution (fun _ => 0) g a = 0 := by
  induction a <;> simp_all [convolution]

theorem vandermonde (k J a : Nat) :
    convolution (bin k) (bin J) a = bin (k+J) a := by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp [convolution]
    | succ a =>
      rw [convolution, bin_zero, Nat.one_mul]
      have eq : (fun z => bin 0 (z+1)) = (fun _ => 0) := by funext z; rfl
      rw [eq, conv_zero, Nat.add_zero, Nat.zero_add]
  | succ k ih =>
    cases a with
    | zero => simp [convolution]
    | succ a =>
      rw [convolution]
      have eq : (fun z => bin (k+1) (z+1)) =
          (fun z => bin k z + bin k (z+1)) := by funext z; rfl
      rw [eq, conv_add, bin_zero, Nat.one_mul, ih a, Nat.succ_add, pascal (k+J) a]
      have aux := ih (a+1)
      rw [convolution, bin_zero, Nat.one_mul] at aux
      omega

/-- Termwise comparison, with the denominators cleared. -/
theorem conv_le (f h g : Nat → Nat) (a L R : Nat)
    (each : ∀ z, z ≤ a → L * f z ≤ R * h z) :
    L * convolution f g a ≤ R * convolution h g a := by
  induction a generalizing f h with
  | zero =>
    simp only [convolution, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (each 0 (by omega))
  | succ a ih =>
    simp only [convolution, Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (each 0 (by omega)))
      (ih (fun z => f (z+1)) (fun z => h (z+1)) (fun z hz => each _ (by omega)))

/-- Pay for each witness set out of a common factor R/L. The remaining
positive answers occupy a-z of the J positions. -/
theorem weighted (f : Nat → Nat) (N k J a L R : Nat) (hk : 0 < k) (hN : k ≤ N)
    (cap : ∀ z, z ≤ a → f z ≠ 0 →
      f z ≤ bin N z ∧ 2*z ≤ k ∧ L*(2*N)^z ≤ R*k^z) :
    L * convolution f (bin J) a ≤ R * bin (k+J) a := by
  rw [← vandermonde]
  apply conv_le
  intro z hz
  by_cases h : f z = 0
  · simp [h]
  obtain ⟨count, small, cost⟩ := cap z hz h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := z) hk)
  calc
    k^z * (L * f z) = L * (k^z * f z) := by ac_rfl
    _ ≤ L * (k^z * bin N z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ count)
    _ ≤ L * ((2*N)^z * bin k z) := Nat.mul_le_mul_left _ (compare_bin N k z small hN)
    _ = L * (2*N)^z * bin k z := by rw [Nat.mul_assoc]
    _ ≤ R * k^z * bin k z := Nat.mul_le_mul_right _ cost
    _ = k^z * (R * bin k z) := by ac_rfl

/-- Equation (1) of the paper, multiplied by k^h. The first factor
of the convolution vanishes above the witness budget h. -/
theorem replay_bound (N k J a h : Nat) (hk : 0 < k) (hN : k ≤ N) (ha : 2*a ≤ k) :
    k^h * convolution (fun z => if z ≤ h then bin N z else 0) (bin J) a ≤
      (2*N)^h * bin (k+J) a := by
  apply weighted _ N k J a _ _ hk hN
  intro z za present
  have zh : z ≤ h := Classical.byContradiction fun above => present (if_neg above)
  refine ⟨by simp [zh], by omega, ?_⟩
  calc
    k^h * (2*N)^z = k^(h-z) * k^z * (2*N)^z := by rw [← Nat.pow_add, Nat.sub_add_cancel zh]
    _ ≤ (2*N)^(h-z) * k^z * (2*N)^z :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    _ = (2*N)^(h-z) * (2*N)^z * k^z := by ac_rfl
    _ = (2*N)^h * k^z := by rw [← Nat.pow_add, Nat.sub_add_cancel zh]

/-- The search uses an integer budget C for the whole witness field. -/
theorem cancellation (f : Nat → Nat) (N k J a C : Nat) (hk : 0 < k) (hN : k ≤ N)
    (cap : ∀ z, z ≤ a → f z ≠ 0 →
      f z ≤ bin N z ∧ 2*z ≤ k ∧ (2*N)^z ≤ C*k^z) :
    convolution f (bin J) a ≤ C * bin (k+J) a := by
  simpa using weighted f N k J a 1 C hk hN (by simpa using cap)

end EqualUnions.Counting
