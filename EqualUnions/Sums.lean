import Std

/-!
# Finite sums with multiplicities

A list may enumerate labels, samples, or paths in a decision tree.
Each occurrence has unit weight, even when two outcomes coincide.
-/

namespace EqualUnions

variable {X : Type u} {Y : Type v}

/-- Sum a natural-valued function over the entries of a list. -/
def total (xs : List X) (f : X → Nat) : Nat := (xs.map f).sum

@[simp] theorem total_nil (f : X → Nat) : total [] f = 0 := rfl

@[simp] theorem total_cons (x : X) (xs : List X) (f : X → Nat) :
    total (x :: xs) f = f x + total xs f := rfl

theorem total_append (xs ys : List X) (f : X → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  simp [total]

theorem total_map (xs : List X) (g : X → Y) (f : Y → Nat) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by
  simp [total, Function.comp_def]

theorem total_perm {xs ys : List X} (hp : xs.Perm ys) (f : X → Nat) :
    total xs f = total ys f :=
  (hp.map f).sum_nat

@[simp] theorem total_const (xs : List X) (c : Nat) :
    total xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [total_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

@[simp] theorem total_zero (xs : List X) : total xs (fun _ => 0) = 0 := by
  rw [total_const, Nat.mul_zero]

theorem total_add (xs : List X) (f g : X → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [total_cons, ih, total_cons, total_cons]; omega

theorem total_mul (xs : List X) (k : Nat) (f : X → Nat) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [total_cons, ih, total_cons, Nat.mul_add]

theorem total_mono {xs : List X} {f g : X → Nat} (le : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [total_cons, total_cons]
    exact Nat.add_le_add (le x (by simp)) (ih fun y hy => le y (by simp [hy]))

theorem le_total {xs : List X} {x : X} (f : X → Nat) (hx : x ∈ xs) :
    f x ≤ total xs f := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem hx
  rw [total_append, total_cons]
  omega

theorem total_eq {xs : List X} {f g : X → Nat} (eq : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g :=
  congrArg List.sum (List.map_congr_left eq)

/-- Count the same weighted pairs in either order. -/
theorem total_swap (xs : List X) (ys : List Y) (f : X → Y → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [total_cons, total_add, ih]

/-- A uniform bound on column sums bounds the sum of all row sums. -/
theorem total_le_columns {xs : List X} {ys : List Y} (f : X → Y → Nat)
    {h limit : Nat} (bound : ∀ y ∈ ys, h * total xs (fun x => f x y) ≤ limit) :
    h * total xs (fun x => total ys (f x)) ≤ ys.length * limit := by
  rw [total_swap, ← total_mul, ← total_const]
  exact total_mono bound

theorem total_filter (xs : List X) (p : X → Bool) (f : X → Nat) :
    total (xs.filter p) f = total xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h, ih]

theorem total_test (xs : List X) (p : X → Bool) :
    total xs (fun x => if p x then 1 else 0) = (xs.filter p).length := by
  rw [← total_filter xs p (fun _ => 1), total_const, Nat.mul_one]

theorem total_indicator (xs : List X) (p : X → Prop) [DecidablePred p] :
    total xs (fun x => if p x then 1 else 0) = (xs.filter (fun x => decide (p x))).length := by
  simpa using total_test xs (fun x => decide (p x))

end EqualUnions
