import EqualUnions.Population
import EqualUnions.Headers

/-!
An exact first moment calculation for the number of light-row hits
on an unordered t-set. It gives a simultaneous bound on the cost of
every transmitted count, no matter which labels the controller keeps.
-/
namespace EqualUnions.Moments

open EqualUnions.Population EqualUnions.Upper EqualUnions.Headers EqualUnions.Counting
variable {X R : Type}

def count (p : X → Bool) (A : List X) := (A.filter p).length

private theorem count_cons (p : X → Bool) (x : X) (A : List X) :
    count p (x::A) = (if p x then 1 else 0) + count p A := by
  cases hx : p x <;> simp [count, hx, Nat.add_comm]

private theorem by_first (p : X → Bool) (x : X) (xs : List X) (j : Nat) :
    total (choose (x :: xs) (j+1)) (count p) =
      bin xs.length j * (if p x then 1 else 0) +
      total (choose xs j) (count p) + total (choose xs (j+1)) (count p) := by
  rw [choose]
  have part : ∀ U V : List (List X),
      total (U ++ V) (count p) = total U (count p) + total V (count p) := by
    intro U V
    simp [total]
  have pull : total ((choose xs j).map (fun ys => x::ys)) (count p) =
      total (choose xs j) (fun ys => (if p x then 1 else 0) + count p ys) := by
    unfold total
    rw [List.map_map]
    simp only [Function.comp_def, count_cons]
  rw [part, pull, total_add, total_const, choose_length]

theorem first_moment (p : X → Bool) (xs : List X) (j : Nat) :
    total (choose xs (j+1)) (count p) = bin (xs.length-1) j * count p xs := by
  induction xs generalizing j with
  | nil => simp [count, choose]
  | cons x xs ih =>
    rw [by_first, count_cons, Nat.mul_add, List.length_cons, Nat.add_sub_cancel, ih]
    suffices rest : total (choose xs j) (count p) + bin (xs.length - 1) j * count p xs =
        bin xs.length j * count p xs by rw [Nat.add_assoc, rest]
    cases j with
    | zero =>
      have z : total (choose xs 0) (count p) = 0 := by cases xs <;> simp [choose, count]
      simp [z]
    | succ j =>
      rw [ih, ← Nat.add_mul]
      cases xs with
      | nil => simp [count]
      | cons y ys => simp [pascal]

theorem scaled_mean (p : X → Bool) (xs : List X) (t : Nat) (ht : 0 < t) :
    xs.length * total (choose xs t) (count p) =
      bin xs.length t * (t * count p xs) := by
  cases t with
  | zero => omega
  | succ j =>
    rw [first_moment]
    cases xs with
    | nil => simp [bin]
    | cons y ys =>
      rw [List.length_cons, Nat.add_sub_cancel, ← Nat.mul_assoc, ← step, Nat.mul_comm (j+1),
        Nat.mul_assoc]

theorem depth_excess (c w : Nat) : 2^w * (depth c - w) ≤ c := by
  by_cases ok : depth c ≤ w
  · rw [Nat.sub_eq_zero_of_le ok, Nat.mul_zero]
    exact Nat.zero_le _
  obtain ⟨low, _⟩ := depth_bounds c
  have gain := Nat.mul_le_mul_left (2^w) (Nat.lt_two_pow_self (n := depth c-w))
  rw [← Nat.pow_add, Nat.add_sub_of_le (by omega : w ≤ depth c), Nat.mul_succ] at gain
  have pos := Nat.two_pow_pos w
  omega

variable (H : R → X → Bool) (rows : List R) (M t : Nat) (V : List X)

def excess (r : R) (Y : List X) : Nat :=
  let w := weight H M t V r
  if w < M then depth (count (H r) Y) - w else 0

theorem mean_excess (ht : 0 < t) (size : 0 < V.length) (r : R) :
    total (choose V t) (excess H M t V r) ≤ bin V.length t * 2 := by
  let w := weight H M t V r
  by_cases light : w < M
  · have lo : total (choose V t) (fun ys => 2^w * excess H M t V r ys) ≤
        total (choose V t) (count (H r)) := by
      apply total_mono
      intro y _
      change 2^w * (if w < M then depth (count (H r) y) - w else 0) ≤ _
      rw [if_pos light]
      exact depth_excess _ _
    rw [total_mul] at lo
    have cap : t * count (H r) V ≤ 2^(w+1)*V.length :=
      Nat.le_trans (Nat.le_add_left _ V.length)
        (Nat.le_of_lt (cost_upper _ _ _ _ size light))
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos size (Nat.two_pow_pos w))
    calc
      _ = V.length * (2^w * total (choose V t) (excess H M t V r)) := by rw [Nat.mul_assoc]
      _ ≤ V.length * total (choose V t) (count (H r)) := Nat.mul_le_mul_left _ lo
      _ = bin V.length t * (t * count (H r) V) := scaled_mean _ _ _ ht
      _ ≤ bin V.length t * (2^(w+1)*V.length) := Nat.mul_le_mul_left _ cap
      _ = _ := by rw [Nat.pow_succ]; ac_rfl
  · have eq : excess H M t V r = (fun _ => 0) := by
      funext Y
      exact if_neg light
    rw [eq, total_zero]
    exact Nat.zero_le _

def extra (Y : List X) := total rows (fun r => excess H M t V r Y)
def costly (Y : List X) := decide (8*rows.length < extra H rows M t V Y)

theorem few_costly (ht : 0 < t) (size : 0 < V.length) (qpos : 0 < rows.length) :
    4 * ((choose V t).filter (costly H rows M t V)).length ≤ bin V.length t := by
  let D := choose V t
  let bad := costly H rows M t V
  have high : total D (fun y => (8*rows.length)*(if bad y then 1 else 0)) ≤
      total D (extra H rows M t V) := by
    apply total_mono
    intro y _
    split
    · rename_i h
      rw [Nat.mul_one]
      exact Nat.le_of_lt (of_decide_eq_true h)
    · simp
  rw [total_mul, total_test] at high
  have fit : total D (extra H rows M t V) ≤ rows.length*(bin V.length t*2) := by
    unfold extra
    rw [total_swap, ← total_const rows]
    exact total_mono fun r _ => mean_excess _ _ _ _ ht size r
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*rows.length by omega)
  calc
    _ = 8*rows.length*(D.filter bad).length := by
      change 2*rows.length*(4*(D.filter bad).length) = _
      rw [show 8 = 2*4 by decide]
      ac_rfl
    _ ≤ rows.length*(bin V.length t*2) := Nat.le_trans high fit
    _ = _ := by ac_rfl

end EqualUnions.Moments
