import EqualUnions.Design
import EqualUnions.Hash

/-!
# Binary designs for prescribed collision shapes

Here a design with q rows has row type Fin q. In addition to the sharp
dense boundary, the sparse estimate uses any integer d with n ≤ 2^d k.
This formulation avoids real-valued logarithms.
-/

namespace EqualUnions.Construction

open EqualUnions.Resolve

variable {X : Type}

/-- The minimum prescribed size fits twice when there are at least two sides. -/
private theorem room (sizes : List Nat) (u : Nat) (arity : 2 ≤ sizes.length)
    (big : ∀ v ∈ sizes, u ≤ v) : 2*u ≤ sizes.sum := by
  apply Nat.le_trans (Nat.mul_le_mul_right u arity)
  clear arity
  induction sizes with
  | nil => simp
  | cons v vs ih =>
    have first := big v (by simp)
    have rest := ih (fun w hw => big w (List.mem_cons_of_mem _ hw))
    rw [List.length_cons, Nat.succ_mul, List.sum_cons]
    omega

/-- Code a pair of row indices by one integer, preserving every test. -/
private theorem single_index {a b : Nat} (pos : 0 < b)
    {sizes : List Nat} (H : Replay.Table (Fin a × Fin b) X) (avoid : Avoids H sizes) :
    ∃ H' : Replay.Table (Fin (a*b)) X, Avoids H' sizes := by
  let decode := fun i : Fin (a*b) =>
    ((⟨i.val / b, (Nat.div_lt_iff_lt_mul pos).mpr i.isLt⟩ : Fin a),
     (⟨i.val % b, Nat.mod_lt _ pos⟩ : Fin b))
  have range : ∀ p : Fin a × Fin b, p.2.val + p.1.val * b < a*b := by
    intro p
    have h := Nat.mul_le_mul_right b p.1.isLt
    rw [Nat.succ_mul] at h
    omega
  let encode := fun p : Fin a × Fin b => (⟨p.2.val + p.1.val * b, range p⟩ : Fin (a*b))
  have inverse : ∀ p, decode (encode p) = p := by
    intro p
    apply Prod.ext
    · apply Fin.ext
      change (p.2.val + p.1.val * b) / b = p.1.val
      rw [Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt p.2.isLt, Nat.zero_add]
    · apply Fin.ext
      change (p.2.val + p.1.val * b) % b = p.2.val
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
  refine ⟨fun i => H (decode i), ?_⟩
  rintro ⟨blocks, lengths, unique, W, word⟩
  apply avoid
  refine ⟨blocks, lengths, unique, fun p => W (encode p), ?_⟩
  intro block hb p
  simpa only [EqualUnions.Repair.Hit, inverse] using word block hb (encode p)

/-- At the dense endpoint, D rows suffice and no smaller number works. -/
theorem exact_dense (labels : List X) (sizes : List Nat) (u : Nat)
    (allX : ∀ x, x ∈ labels) (nd : labels.Nodup) (arity : 2 ≤ sizes.length)
    (pos : 0 < u) (big : ∀ v ∈ sizes, u ≤ v)
    (fits : sizes.sum ≤ labels.length)
    (cutoff : (labels.length - sizes.sum)/(sizes.length - 1) + 1 ≤ u+1) :
    (∃ H : Replay.Table (Fin ((labels.length - sizes.sum)/(sizes.length - 1) + 1)) X,
      Avoids H sizes) ∧
    ∀ (q : Nat) (H : Replay.Table (Fin q) X), Avoids H sizes →
      (labels.length - sizes.sum)/(sizes.length - 1) + 1 ≤ q := by
  have lower := room sizes u arity big
  refine ⟨Design.grouped labels sizes allX arity (by omega) fits, ?_⟩
  intro q H avoid
  have full : ∀ i : Fin q, i ∈ List.finRange q := by
    intro i
    refine List.mem_iff_getElem.mpr ⟨i.val, by simp, ?_⟩
    rw [List.getElem_finRange]
    rfl
  have bound := Dense.dense H labels (List.finRange q) sizes u nd full arity fits big avoid
  rwa [Nat.min_eq_right cutoff, List.length_finRange] at bound

/-- The sparse construction from a separating hash family. -/
private theorem from_hashes (labels : List X) (sizes : List Nat) (u d : Nat)
    (allX : ∀ x, x ∈ labels) (nd : labels.Nodup) (minimum : u ∈ sizes)
    (pos : 0 < u) (fs : List (X → Fin (4*u))) (count : fs.length = 3+2*d+1)
    (sep : ∀ p ∈ Design.challenges labels sizes.sum u,
      ∃ f ∈ fs, ∃ x ∈ p.2, f x ∉ p.1.map f) :
    ∃ H : Replay.Table (Fin (8*u*(2+d))) X, Avoids H sizes := by
  obtain ⟨H, avoid⟩ := Design.buckets labels sizes u (4*u) allX nd minimum fs sep
  have bound := single_index (by omega) H avoid
  have eq : fs.length * (4*u) = 8*u*(2+d) := by
    rw [count, show 3+2*d+1 = 2*(2+d) by omega, show (8 : Nat) = 2*4 by rfl]
    ac_rfl
  rwa [eq] at bound

/-- The sparse hash upper bound, with d chosen so that n ≤ 2^d k. -/
theorem sparse (labels : List X) (sizes : List Nat) (u d : Nat)
    (allX : ∀ x, x ∈ labels) (nd : labels.Nodup) (arity : 2 ≤ sizes.length)
    (minimum : u ∈ sizes) (pos : 0 < u) (big : ∀ v ∈ sizes, u ≤ v)
    (bound : labels.length ≤ 2^d * sizes.sum) :
    ∃ H : Replay.Table (Fin (8*u*(2+d))) X, Avoids H sizes := by
  have size := Nat.le_trans (Design.challenges_length labels sizes.sum u)
    (Growth.challenge_count labels.length sizes.sum d bound)
  obtain ⟨fs, len, sep⟩ := Hash.hashes_append (Design.challenges labels sizes.sum u)
    u sizes.sum (3+2*d) pos (room sizes u arity big) size (fun _ hp => Design.valid nd hp)
  exact from_hashes labels sizes u d allX nd minimum pos fs len sep

/-- The two constructions together, using the smaller number of rows. -/
theorem upper (labels : List X) (sizes : List Nat) (u d : Nat)
    (allX : ∀ x, x ∈ labels) (nd : labels.Nodup) (arity : 2 ≤ sizes.length)
    (minimum : u ∈ sizes) (pos : 0 < u) (big : ∀ v ∈ sizes, u ≤ v)
    (fits : sizes.sum ≤ labels.length) (bound : labels.length ≤ 2^d * sizes.sum) :
    ∃ H : Replay.Table (Fin (min ((labels.length - sizes.sum)/(sizes.length-1)+1)
      (8*u*(2+d)))) X, Avoids H sizes := by
  by_cases cheaper : (labels.length - sizes.sum)/(sizes.length-1)+1 ≤ 8*u*(2+d)
  · rw [Nat.min_eq_left cheaper]
    have lower := room sizes u arity big
    exact Design.grouped labels sizes allX arity (by omega) fits
  · rw [Nat.min_eq_right (by omega : 8*u*(2+d) ≤ (labels.length - sizes.sum)/(sizes.length-1)+1)]
    exact sparse labels sizes u d allX nd arity minimum pos big bound

end EqualUnions.Construction
