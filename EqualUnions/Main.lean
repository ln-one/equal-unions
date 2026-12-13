import EqualUnions.Lower
import EqualUnions.Construction

/-!
# Equal unions of disjoint groups with prescribed sizes

The public interface uses only finite binary tables and lists of positive
sizes. Repeating a column is allowed. Flattened lists with no duplicate
labels encode mutually disjoint groups with no internal repetitions.
-/
namespace EqualUnions

open Resolve Population
variable {n q : Nat} {sizes : List Nat} {u : Nat}

/-- The number of rows in the grouping construction. -/
def denseTerm (n : Nat) (sizes : List Nat) :=
  (n-sizes.sum)/(sizes.length-1)+1

/-- Comparable to min(D, u log₂(en/k)) by absolute constants. -/
def scale (n : Nat) (sizes : List Nat) (u : Nat) :=
  min (denseTerm n sizes) (u*(1+level n sizes.sum))

def possible (n : Nat) (sizes : List Nat) (q : Nat) : Prop :=
  ∃ H : Fin q → Fin n → Bool, Avoids H sizes

theorem fin_mem {m : Nat} (x : Fin m) : x ∈ List.finRange m := by
  refine List.mem_iff_getElem.mpr ⟨x.val, by simp, ?_⟩
  rw [List.getElem_finRange]
  rfl

theorem sparse_log (n k u q : Nat) (pos : 0 < k) (fit : k ≤ n)
    (power : n^u ≤ 2^(2184*q)*k^u) : u * level n k ≤ 2184*q := by
  have low := (level_bounds pos fit).1
  have bound := Nat.le_trans (Nat.pow_le_pow_left low u) power
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (level n k)] at bound
  have le := Nat.le_of_mul_le_mul_right bound (Nat.pow_pos pos)
  apply Nat.le_of_not_gt
  intro lt
  have more := Nat.pow_le_pow_right (n:=2) (by decide) lt
  rw [Nat.pow_succ] at more
  have positive := Nat.two_pow_pos (2184*q)
  omega

/-- A collision survives merging all groups after the first. -/
theorem of_merged {rest : List Nat} (many : rest ≠ [])
    (pair : possible n [u, rest.sum] q) : possible n (u :: rest) q := by
  obtain ⟨H, avoids⟩ := pair
  refine ⟨H, ?_⟩
  rintro ⟨blocks, lengths, distinct, W, same⟩
  cases blocks with
  | nil => simp at lengths
  | cons first tail =>
    obtain ⟨size, sizes⟩ := List.cons.inj lengths
    obtain ⟨b, hb⟩ : ∃ b, b ∈ tail := by
      cases tail with
      | nil => exact (many sizes.symm).elim
      | cons b _ => exact ⟨b, by simp⟩
    apply avoids
    refine ⟨[first, tail.flatten], ?_, ?_, W, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.length_flatten, size, sizes]
    · simpa using distinct
    intro block member row
    rcases List.mem_cons.mp member with rfl | last
    · exact same _ (by simp) row
    obtain rfl := List.mem_singleton.mp last
    constructor
    · rintro ⟨x, hx, hit⟩
      obtain ⟨group, hg, inGroup⟩ := List.mem_flatten.mp hx
      exact (same group (List.mem_cons_of_mem _ hg) row).mp ⟨x, inGroup, hit⟩
    · intro active
      obtain ⟨x, hx, hit⟩ := (same b (List.mem_cons_of_mem _ hb) row).mpr active
      exact ⟨x, List.mem_flatten.mpr ⟨b, hb, hx⟩, hit⟩

/-- In the sparse range the logarithmic term alone is a lower bound
up to a constant. This estimate is independent of the number of groups. -/
theorem sparse_lower (arity : 2 ≤ sizes.length) (positive : 0 < u)
    (small : ∀ v ∈ sizes, u ≤ v) (large : 2*sizes.sum ≤ n) (ok : possible n sizes q) :
    u * (1 + level n sizes.sum) ≤ 2185*q := by
  obtain ⟨H, avoids⟩ := ok
  have kpos := Nat.le_trans (Nat.mul_le_mul_right u arity) (Lower.sum_floor sizes u small)
  have base : u < q := by
    simpa using Dense.sparse H (List.finRange n) (List.finRange q) sizes u
      fin_mem (Hash.colors_distinct n) fin_mem (by omega) small (by simpa) avoids
  have power : n^u ≤ 2^(2184*q)*sizes.sum^u := by
    simpa using Lower.sparse H (List.finRange n) (List.finRange q) sizes u
      (Hash.colors_distinct n) fin_mem fin_mem arity positive small (by simpa) avoids
  have le := sparse_log n sizes.sum u q (by omega) (by omega) power
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem lower (arity : 2 ≤ sizes.length) (positive : 0 < u)
    (small : ∀ v ∈ sizes, u ≤ v) (fits : sizes.sum ≤ n) (ok : possible n sizes q) :
    min (u+1) (denseTerm n sizes) ≤ q ∧ scale n sizes u ≤ 2185*q := by
  obtain ⟨H, avoids⟩ := ok
  have kpos := Nat.le_trans (Nat.mul_le_mul_right u arity) (Lower.sum_floor sizes u small)
  have dense : min (u+1) (denseTerm n sizes) ≤ q := by
    simpa [denseTerm] using Dense.dense H (List.finRange n) (List.finRange q) sizes u
      (Hash.colors_distinct n) fin_mem arity (by simpa) small avoids
  refine ⟨dense, ?_⟩
  unfold scale
  by_cases large : 2*sizes.sum ≤ n
  · exact Nat.le_trans (Nat.min_le_right _ _)
      (sparse_lower arity positive small large ⟨H, avoids⟩)
  · have zero : level n sizes.sum = 0 := by
      have lb := (level_bounds (by omega : 0 < sizes.sum) fits).1
      apply Nat.eq_zero_of_not_pos
      intro gt
      have high := Nat.pow_le_pow_right (n:=2) (by decide) gt
      have low := Nat.le_trans (Nat.mul_le_mul_right sizes.sum high) lb
      omega
    rw [zero, Nat.add_zero, Nat.mul_one]
    omega

theorem least (P : Nat → Prop) (N : Nat) (p : P N) :
    ∃ a, P a ∧ ∀ b, P b → a ≤ b := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases done : ∀ b, P b → N ≤ b
    · exact ⟨N, p, done⟩
    obtain ⟨b, fail⟩ := Classical.not_forall.mp done
    have pb : P b := Classical.byContradiction (fun no => fail (fun h => (no h).elim))
    exact ih b (Nat.lt_of_not_ge (fun le => fail (fun _ => le))) pb

/-- Finite two-sided version of the prescribed-sizes theorem.
The first two clauses assert actual attainability and minimality.
At the dense cutoff the exact number, not only its order, is obtained. -/
theorem prescribed (n : Nat) (sizes : List Nat) (u : Nat)
    (arity : 2 ≤ sizes.length) (minimum : u ∈ sizes) (positive : 0 < u)
    (small : ∀ v ∈ sizes, u ≤ v) (fits : sizes.sum ≤ n) :
    ∃ q : Nat, possible n sizes q ∧ (∀ p, possible n sizes p → q ≤ p) ∧
      scale n sizes u ≤ 2185*q ∧ q ≤ 24*scale n sizes u ∧
      (denseTerm n sizes ≤ u+1 → q = denseTerm n sizes) := by
  let L := level n sizes.sum
  let D := denseTerm n sizes
  let Q := min D (8*u*(2+(L+1)))
  have floorBound := Nat.le_trans (Nat.mul_le_mul_right u arity) (Lower.sum_floor sizes u small)
  have bound : n ≤ 2^(L+1)*sizes.sum :=
    Nat.le_of_lt (level_bounds (by omega : 0 < sizes.sum) fits).2
  have witness : possible n sizes Q := by
    have w : possible n sizes (min (denseTerm (List.finRange n).length sizes)
        (8*u*(2+(L+1)))) :=
      Construction.upper (List.finRange n) sizes u (L+1) fin_mem (Hash.colors_distinct n)
        arity minimum positive small (by simpa) (by simpa)
    rw [List.length_finRange] at w
    exact w
  obtain ⟨q, ok, opt⟩ := least (possible n sizes) Q witness
  have cap : q ≤ Q := opt Q witness
  obtain ⟨dense, order⟩ := lower arity positive small fits ok
  refine ⟨q, ok, opt, order, ?_, ?_⟩
  · have smallQ : 8*u*(2+(L+1)) ≤ 24*(u*(1+L)) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm 8, Nat.mul_left_comm 24]
      exact Nat.mul_le_mul_left _ (by omega)
    change q ≤ 24*min D (u*(1+L))
    unfold Q at cap
    omega
  · change D ≤ u+1 → q = D
    change min (u+1) D ≤ q at dense
    unfold Q at cap
    omega

end EqualUnions
