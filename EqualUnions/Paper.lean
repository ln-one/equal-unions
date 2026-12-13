import EqualUnions.ThinCapacity

/-!
# Equal Unions with Prescribed Group Sizes

The five numbered results in order. In each statement a
single constant works for all admissible parameters. The finite bounds
with separate constants for the two directions are one step below.
-/
namespace EqualUnions.Paper

open Population Transmission

/-- Comparison in both directions by a common factor. -/
def Comparable (C x y : Nat) : Prop := x ≤ C * y ∧ y ≤ C * x

/-- A pair of explicit bounds gives the stated comparison. -/
private theorem compare {x y a b C : Nat} (lower : y ≤ a * x) (upper : x ≤ b * y)
    (ha : a ≤ C) (hb : b ≤ C) : Comparable C x y :=
  ⟨Nat.le_trans upper (Nat.mul_le_mul_right _ hb),
   Nat.le_trans lower (Nat.mul_le_mul_right _ ha)⟩

/-- Theorem 1. The list need not be sorted. Membership of u and the
lower bound on every entry together say that u is its minimum. -/
theorem equal_unions :
    ∃ C : Nat, 0 < C ∧ ∀ (n : Nat) (sizes : List Nat) (u : Nat),
    2 ≤ sizes.length → u ∈ sizes → 0 < u → (∀ v ∈ sizes, u ≤ v) → sizes.sum ≤ n →
    ∃ q, Optimal (possible n sizes) q ∧ Comparable C q (scale n sizes u) ∧
      (denseTerm n sizes ≤ u + 1 → q = denseTerm n sizes) := by
  refine ⟨2185, by decide, ?_⟩
  intro n sizes u many mem pos small fit
  obtain ⟨q, existsTable, least, lower, upper, dense⟩ :=
    prescribed n sizes u many mem pos small fit
  exact ⟨q, ⟨existsTable, least⟩, compare lower upper (by decide) (by decide), dense⟩

/-- Merging all groups except a smallest one changes the optimum by
at most an absolute factor when n is at least twice the total size. -/
theorem merging {n u q p : Nat} {rest : List Nat} (many : rest ≠ []) (pos : 0 < u)
    (small : ∀ v ∈ rest, u ≤ v) (large : 2 * (u + rest.sum) ≤ n)
    (original : Optimal (possible n (u :: rest)) q)
    (merged : Optimal (possible n [u, rest.sum]) p) :
    q ≤ p ∧ p ≤ 24 * (2185 * q) := by
  refine ⟨original.2 p (of_merged many merged.1), ?_⟩
  have len : 0 < rest.length := List.length_pos_iff.mpr many
  have mass : u ≤ rest.sum := by
    calc
      u = 1*u := (Nat.one_mul u).symm
      _ ≤ rest.length*u := Nat.mul_le_mul_right u len
      _ ≤ rest.sum := Lower.sum_floor rest u small
  have bound := sparse_lower (u := u) (by simp; omega)
    pos (by simpa using small) (by simpa using large) original.1
  obtain ⟨r, ok, _, _, upper, _⟩ := prescribed n [u, rest.sum] u (by simp)
    (by simp) pos (by simp [mass]) (by simp; omega)
  apply Nat.le_trans (merged.2 r ok)
  apply Nat.le_trans upper
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (Nat.min_le_right _ _) (by simpa using bound)

/-- Corollary 2. Each set of exactly k labels has a row hitting
between one and d of them. -/
theorem one_success :
    ∃ C : Nat, 0 < C ∧ ∀ n k d, 0 < d → d < k → k ≤ n →
    ∃ q, Optimal (One n k d) q ∧ Comparable C q (order n k d) ∧
      (groups n k d ≤ k / (d + 1) + 1 → q = groups n k d) := by
  refine ⟨262144, by decide, ?_⟩
  intro n k d pos dk fit
  obtain ⟨q, optimal, lower, upper, dense⟩ := single n k d pos dk fit
  exact ⟨q, optimal, compare lower upper (by decide) (by decide), dense⟩

/-- Corollary 3. The two promises are exactly k and at most k active
stations. The lower bound for the former and the upper bound for
the latter suffice for both. -/
theorem all_successes :
    ∃ C : Nat, 0 < C ∧ ∀ n k d, 0 < d → d < k → k ≤ n →
    ∃ a b, Optimal (Exact n k d) a ∧ Optimal (All n k d) b ∧ a ≤ b ∧
      Comparable C (a * d) (k * (1 + level n k)) ∧
      Comparable C (b * d) (k * (1 + level n k)) := by
  refine ⟨65536, by decide, ?_⟩
  intro n k d pos dk fit
  obtain ⟨a, b, exactOpt, allOpt, le, lower, upper⟩ := clearing n k d pos dk fit
  have ab := Nat.mul_le_mul_right d le
  have upperExact := Nat.le_trans ab upper
  have lowerAll := Nat.le_trans lower (Nat.mul_le_mul_left _ ab)
  exact ⟨a, b, exactOpt, allOpt, le,
    compare lower upperExact (by decide) (by decide),
    compare lowerAll upper (by decide) (by decide)⟩

/-- Corollary 4. Each of the two parts can have any size from one to r. -/
theorem code_length :
    ∃ C : Nat, 0 < C ∧ ∀ n r, 2 ≤ n → 0 < r → r ≤ n →
    ∃ q, Optimal (Disjoint.existsTable n r) q ∧ Comparable C q (r * (1 + level n r)) := by
  refine ⟨131072, by decide, ?_⟩
  intro n r hn hr fit
  obtain ⟨q, optimal, lower, upper⟩ := Disjoint.optimal n r hn hr fit
  exact ⟨q, optimal, compare lower upper (by decide) (by decide)⟩

/-- At every sufficiently large height q, the maximum M exists and
q/(Cr) ≤ log₂ M ≤ Cq/r. The starting height may depend on r. -/
def Exponential (C r : Nat) (P : Nat → Nat → Prop) : Prop :=
  ∃ Q, ∀ q ≥ Q, ∃ M, P M q ∧ (∀ n, P n q → n ≤ M) ∧
    2 ^ q ≤ M ^ (C * r) ∧ M ^ r ≤ 2 ^ (C * q)

/-- Corollary 5. Both families have inverse-linear rate. -/
theorem rates :
    ∃ C : Nat, 0 < C ∧
    (∀ r, 1 ≤ r → Exponential C r (fun n q => Disjoint.existsTable n r q)) ∧
    (∀ k, 2 ≤ k → Exponential C k (fun n q => Thin.Family n k q)) := by
  refine ⟨393216, by decide, ?_, ?_⟩
  · intro r pos
    refine ⟨max (262144 * r) (4 * r * r), ?_⟩
    intro q long
    obtain ⟨M, code, best, lower, upper⟩ := Disjoint.capacity r q pos (by omega) (by omega)
    exact ⟨M, code, best, lower, Nat.le_trans upper (Nat.pow_le_pow_right (by decide) (by omega))⟩
  · intro k pos
    refine ⟨max (131072 * k) (2 * k * k), ?_⟩
    intro q long
    obtain ⟨M, code, best, lower, upper⟩ := Thin.capacity k q pos (by omega) (by omega)
    have positive : 0 < M := by
      apply Nat.pos_of_ne_zero
      intro zero
      rw [zero, Nat.zero_pow (by omega)] at lower
      exact Nat.not_le_of_lt (Nat.two_pow_pos q) lower
    exact ⟨M, code, best,
      Nat.le_trans lower (Nat.pow_le_pow_right positive (by omega)),
      Nat.le_trans upper (Nat.pow_le_pow_right (by decide) (by omega))⟩

end EqualUnions.Paper
