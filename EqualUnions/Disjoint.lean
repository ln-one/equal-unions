import EqualUnions.Transmission

/-!
# Disjointly superimposed matrices

The requirement runs over every pair of nonempty disjoint sets with
at most r elements each, even when their sizes differ. A positive
answer on one side and no answer on the other distinguishes them.
-/
namespace EqualUnions.Disjoint
open EqualUnions.Resolve EqualUnions.Population EqualUnions.Thin
open EqualUnions.Repair
variable {X R : Type}

/-- A label cannot be repeated inside either group or occur on both sides. -/
def Superimposed (H : Replay.Table R X) (r : Nat) : Prop :=
  ∀ A B : List X, (A ++ B).Nodup → 0 < A.length → A.length ≤ r →
    0 < B.length → B.length ≤ r →
    ¬ (∀ i, Hit (fun row x => H row x = true) i A ↔ Hit (fun row x => H row x = true) i B)

theorem prescribed_pair {H : Replay.Table R X} {r a b : Nat}
    (ok : Superimposed H r) (ap : 0 < a) (ar : a ≤ r) (bp : 0 < b) (br : b ≤ r) :
    Avoids H [a,b] := by
  rintro ⟨blocks, sizes, nd, W, common⟩
  match blocks with
  | [] => simp at sizes
  | [_] => simp at sizes
  | [A,B] =>
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at nd
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at sizes
    exact ok A B nd (by omega) (by omega) (by omega) (by omega) fun i =>
      (common A (by simp) i).trans (common B (by simp) i).symm
  | _::_::_::_ => simp at sizes

/-- Sparse quantitative bound, before passing to a rate. -/
theorem power {n q r : Nat} (H : Fin q → Fin n → Bool) (pos : 0 < r)
    (large : 4*r ≤ n) (ok : Superimposed H r) :
    n^r ≤ 2^(2184*q)*(2*r)^r := by
  have p := Lower.sparse H (List.finRange n) (List.finRange q) [r,r] r
    (Hash.colors_distinct n) fin_mem fin_mem (by simp) pos (by simp)
    (by simp; omega) (prescribed_pair ok pos (Nat.le_refl _) pos (Nat.le_refl _))
  simpa [show r+r = 2*r by omega] using p

theorem order {n q r : Nat} (H : Fin q → Fin n → Bool) (enough : 2 ≤ n)
    (pos : 0 < r) (fits : r ≤ n) (ok : Superimposed H r) :
    r*(1+level n r) ≤ 2186*q := by
  by_cases large : 4*r ≤ n
  · have dense : r < q := by
      have aux := Dense.sparse H (List.finRange n) (List.finRange q) [r,r] r
        fin_mem (Hash.colors_distinct n) fin_mem (by simp) (by simp) (by simp; omega)
        (prescribed_pair ok pos (Nat.le_refl _) pos (Nat.le_refl _))
      simpa using aux
    have logs := sparse_log n (2*r) r q (by omega) (by omega) (power H pos large ok)
    have link : level n r ≤ 1+level n (2*r) := by
      have low := (level_bounds pos fits).1
      have high := (level_bounds (by omega : 0 < 2*r) (by omega : 2*r ≤ n)).2
      apply Nat.le_of_not_gt
      intro wrong
      have step : level n (2*r)+1+1 ≤ level n r := by omega
      have le := Nat.mul_le_mul_right r (Nat.pow_le_pow_right (n:=2) (by decide) step)
      rw [Nat.pow_succ 2 (level n (2*r)+1), Nat.mul_assoc] at le
      omega
    have rate := Nat.mul_le_mul_left r link
    rw [Nat.mul_add, Nat.mul_one] at rate
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · let a := max 1 (n/4)
    have ap : 0 < a := by unfold a; omega
    have ar : a ≤ r := by unfold a; omega
    have dense := Dense.dense H (List.finRange n) (List.finRange q) [a,a] a
      (Hash.colors_distinct n) fin_mem (by simp) (by simp; unfold a; omega)
      (by simp) (prescribed_pair ok ap ar ap ar)
    simp at dense
    have logSmall : level n r ≤ 1 := by
      have low := (level_bounds pos fits).1
      apply Nat.le_of_not_gt
      intro wrong
      have le := Nat.mul_le_mul_right r
        (Nat.pow_le_pow_right (n:=2) (by decide) (show 2 ≤ level n r by omega))
      omega
    have cap := Nat.mul_le_mul_left r (show 1+level n r ≤ 2 by omega)
    unfold a at dense
    omega

theorem of_slots (r : Nat) (slots : List (X → Bool))
    (clears : ∀ S : List X, S.Nodup → S.length ≤ 2*r → run 1 slots S = []) :
    Superimposed (asTable slots) r := by
  intro A B nd ap ar bp br eq
  obtain ⟨slot, mem, served⟩ := first_success 1 slots (A++B) (by rw [List.length_append]; omega)
    (clears _ nd (by rw [List.length_append]; omega))
  obtain ⟨i, hi, same⟩ := List.mem_iff_getElem.mp mem
  have equiv : (∃ x ∈ A, slot x = true) ↔ (∃ x ∈ B, slot x = true) := by
    have h := eq ⟨i, hi⟩
    change (∃ x ∈ A, slots[i] x = true) ↔ (∃ x ∈ B, slots[i] x = true) at h
    rw [same] at h
    exact h
  have has (S : List X) : (∃ x ∈ S, slot x = true) ↔ 0 < (S.filter slot).length :=
    ⟨by rintro ⟨x,hx,hit⟩; exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hx,hit⟩),
     by
       intro size
       cases hm : S.filter slot with
       | nil => simp [hm] at size
       | cons x xs =>
         exact ⟨x, List.mem_filter.mp (by simp [hm] : x ∈ S.filter slot)⟩⟩
  rw [has A, has B] at equiv
  unfold Useful at served
  rw [List.filter_append, List.length_append] at served
  omega

end EqualUnions.Disjoint

namespace EqualUnions.Disjoint
open EqualUnions.Population

def existsTable (n r q : Nat) :=
  ∃ H : Fin q → Fin n → Bool, Superimposed H r

/-- The size bound is per side. The upper construction does not
assume that their combined size is known. -/
theorem optimal (n r : Nat) (enough : 2 ≤ n) (positive : 0 < r) (fits : r ≤ n) :
    ∃ q, Transmission.Optimal (existsTable n r) q ∧
      r*(1+level n r) ≤ 2186*q ∧ q ≤ 131072*(r*(1+level n r)) := by
  let k := min n (2*r)
  have kp : 1 < k := by unfold k; omega
  have kn : k ≤ n := Nat.min_le_left _ _
  have small : level n k ≤ level n r := by
    unfold level
    have dk : 0 < n/k := Nat.div_pos kn (by omega)
    have dr : 0 < n/r := Nat.div_pos fits positive
    apply (Nat.le_log2 (Nat.ne_of_gt dr)).mpr
    apply Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt dk))
    apply (Nat.le_div_iff_mul_le positive).mpr
    exact Nat.le_trans (Nat.mul_le_mul_left _ (show r ≤ k by unfold k; omega))
      (Nat.div_mul_le_self _ _)
  obtain ⟨w, ⟨slots, len, clear⟩, bound⟩ := Transmission.achievable (by decide) kp kn
  have witness : existsTable n r slots.length := by
    refine ⟨Thin.asTable slots, of_slots r slots ?_⟩
    intro S nd sz
    have cap : S.length ≤ n := by
      have le : S.length ≤ (List.finRange n).length :=
        Static.subsetLength nd (fun x _ => fin_mem x)
      simpa using le
    exact clear S nd (by unfold k; omega)
  obtain ⟨q, ok, best⟩ := least (existsTable n r) slots.length witness
  have low : r*(1+level n r) ≤ 2186*q := by
    obtain ⟨H,h⟩ := ok
    exact order H enough positive fits h
  refine ⟨q, ⟨ok, best⟩, low, ?_⟩
  calc
    q ≤ slots.length := best _ witness
    _ = w*1 := by omega
    _ ≤ 65536*(k*(1+level n k)) := bound
    _ ≤ 65536*(2*r*(1+level n r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.min_le_right _ _) (by omega))
    _ = 131072*(r*(1+level n r)) := by
      rw [show 131072 = 65536*2 by decide]
      ac_rfl

end EqualUnions.Disjoint
