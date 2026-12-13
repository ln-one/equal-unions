import Std

/-!
# Counting the paths in the learning argument

A finite deterministic tree is run on each entry of a list.  A node may
read one bit of the current word for free, ask a high-posterior membership
question, or ask about a charged discard.  Arbitrary observations of a
finite word can be represented by successive free nodes.  The input type
is unrestricted and repeating inputs allows integer prior weights.

The posterior condition is checked in the actual list reaching each node,
after all preceding observations and answers.  The per-path discard bound
and successful termination are inputs to the counting argument.  This
file does not postulate independent answers or independent words.
-/

namespace EqualUnions.Questions

universe u
variable {α : Type u}

/-- Observations of the union are free. The other two kinds cost one. -/
inductive Kind where
  | observe
  | high
  | discard

/-- The first subtree is followed on a true bit.  The query at a node
is fixed by the history leading to that node. Its answer may depend on
the original input and the history, including prior deletions. -/
inductive Tree (α : Type u) where
  | stop
  | node (kind : Kind) (bit : α → Bool) (yes no : Tree α)

def charge : Kind → Bool → Nat
  | .observe, _ => 0
  | .high, _ => 1
  | .discard, _ => 1

def positive : Kind → Bool → Nat
  | .observe, _ => 0
  | .high, true => 1
  | .discard, true => 1
  | _, false => 0

def discarded : Kind → Bool → Nat
  | .discard, _ => 1
  | _, _ => 0

/-- Accumulate a statistic on the actual path of one input. -/
def tally (weight : Kind → Bool → Nat) : Tree α → α → Nat
  | .stop, _ => 0
  | .node k bit yes no, x =>
      weight k (bit x) +
        if bit x then tally weight yes x else tally weight no x

/-- Each high-posterior query succeeds on at least a 1/h fraction
of its current population.  Empty branches impose no condition. -/
def Posterior (h : Nat) : Tree α → List α → Prop
  | .stop, _ => True
  | .node k bit yes no, xs =>
      (k = .high → xs.length ≤ h * (xs.filter bit).length) ∧
      Posterior h yes (xs.filter bit) ∧
      Posterior h no (xs.filter fun x => !(bit x))

def total (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + total f xs

theorem split_size (xs : List α) (bit : α → Bool) :
    (xs.filter bit).length + (xs.filter fun x => !(bit x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases e : bit x <;> simp [List.filter, e] <;> omega

/-- Partitioning the list at a query accounts for the cost of that
query and the costs of its two subtrees on their respective inputs. -/
theorem split_total (weight : Kind → Bool → Nat) (k : Kind)
    (bit : α → Bool) (yes no : Tree α) (xs : List α) :
    total (tally weight (.node k bit yes no)) xs =
      ((xs.filter bit).length * weight k true +
        (xs.filter fun x => !(bit x)).length * weight k false) +
      total (tally weight yes) (xs.filter bit) +
      total (tally weight no) (xs.filter fun x => !(bit x)) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    cases e : bit x <;>
      simp [total, tally, List.filter, e, Nat.succ_mul] at ih ⊢ <;> omega

theorem local_charge (k : Kind) (h y n : Nat)
    (heavy : k = .high → y + n ≤ h * y) :
    y * charge k true + n * charge k false ≤
      h * (y * positive k true + n * positive k false) +
      (y * discarded k true + n * discarded k false) := by
  cases k <;> simp [charge, positive, discarded] at heavy ⊢ <;> omega

/-- The total number of membership queries is controlled by the total
number of positive replies and the total number of discard queries. -/
theorem path_charges (h : Nat) (t : Tree α) (xs : List α)
    (law : Posterior h t xs) :
    total (tally charge t) xs ≤
      h * total (tally positive t) xs + total (tally discarded t) xs := by
  induction t generalizing xs with
  | stop =>
    have hz : ∀ (f : Kind → Bool → Nat), total (tally f (.stop : Tree α)) xs = 0 := by
      intro f
      clear law
      induction xs with
      | nil => rfl
      | cons x xs ih => rw [total, ih, tally]
    rw [hz, hz, hz]
    simp
  | node k bit yes no ihY ihN =>
    obtain ⟨heavy, lawY, lawN⟩ := law
    have left := ihY _ lawY
    have right := ihN _ lawN
    have first := local_charge k h (xs.filter bit).length
      (xs.filter fun x => !(bit x)).length (by rw [split_size]; exact heavy)
    rw [split_total, split_total, split_total]
    simp only [Nat.mul_add] at first ⊢
    omega

theorem total_le (f : α → Nat) (xs : List α) (cap : Nat)
    (pointwise : ∀ x ∈ xs, f x ≤ cap) : total f xs ≤ cap * xs.length := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have head := pointwise x (by simp)
    have tail := ih (fun y hy => pointwise y (by simp [hy]))
    rw [total, List.length_cons, Nat.mul_succ]
    omega

/-- The expected cost bound, with the population size kept as a factor
to avoid division and to include the empty population. -/
theorem mean_bound (h a w : Nat) (t : Tree α) (xs : List α)
    (law : Posterior h t xs)
    (hits : ∀ x ∈ xs, tally positive t x ≤ a)
    (drops : ∀ x ∈ xs, tally discarded t x ≤ (h - 1) * w) :
    total (tally charge t) xs ≤ (h * a + (h - 1) * w) * xs.length := by
  calc
    total (tally charge t) xs
        ≤ h * total (tally positive t) xs + total (tally discarded t) xs :=
          path_charges h t xs law
    _ ≤ h * (a * xs.length) + (h - 1) * w * xs.length :=
          Nat.add_le_add (Nat.mul_le_mul_left h (total_le _ _ _ hits))
            (total_le _ _ _ drops)
    _ = (h * a + (h - 1) * w) * xs.length := by
          rw [Nat.add_mul, Nat.mul_assoc h]

/-- A strict overrun of an integer threshold costs at least one extra. -/
theorem overrun_cost (f : α → Nat) (xs : List α) (limit : Nat) :
    (limit + 1) * (xs.filter fun x => !(decide (f x ≤ limit))).length ≤ total f xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    by_cases e : f x ≤ limit
    · simp [total, List.filter, e]
      omega
    · simp [total, List.filter, e, Nat.mul_succ]
      omega

/-- A natural-number Markov bound. This also works when the mean is zero. -/
theorem half_below_twice_mean (f : α → Nat) (xs : List α) (M : Nat)
    (estimate : total f xs ≤ M * xs.length) :
    xs.length ≤ 2 * (xs.filter fun x => decide (f x ≤ 2 * M)).length := by
  let ok := fun x => decide (f x ≤ 2 * M)
  let late := (xs.filter fun x => !(ok x)).length
  have split : (xs.filter ok).length + late = xs.length := split_size xs ok
  have bound : (2 * M + 1) * late ≤ total f xs := overrun_cost f xs (2 * M)
  rw [Nat.succ_mul] at bound
  change xs.length ≤ 2 * (xs.filter ok).length
  by_cases many : xs.length ≤ 2 * late
  · have large := Nat.mul_le_mul_left M many
    rw [show M * (2 * late) = 2 * M * late by ac_rfl] at large
    omega
  · omega

/-- At least half the population finishes in at most J = 2h(a+w)
questions, given the posterior and the two pathwise bounds. -/
theorem half_short (h a w : Nat) (t : Tree α) (xs : List α)
    (law : Posterior h t xs)
    (hits : ∀ x ∈ xs, tally positive t x ≤ a)
    (drops : ∀ x ∈ xs, tally discarded t x ≤ (h - 1) * w) :
    xs.length ≤
      2 * (xs.filter fun x => decide (tally charge t x ≤ 2 * h * (a + w))).length := by
  rw [Nat.mul_assoc 2 h (a + w)]
  apply half_below_twice_mean
  apply Nat.le_trans (mean_bound h a w t xs law hits drops)
  apply Nat.mul_le_mul_right
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ (Nat.sub_le h 1))

/-- If every path stops with exactly a hits, take the successful inputs
as an actual sublist. This selection is made only after all posterior
conditions have been checked on the original list. -/
theorem learn_half (h a w : Nat) (t : Tree α) (xs : List α)
    (law : Posterior h t xs)
    (finish : ∀ x ∈ xs, tally positive t x = a)
    (drops : ∀ x ∈ xs, tally discarded t x ≤ (h - 1) * w) :
    ∃ ys : List α, ys.Sublist xs ∧ xs.length ≤ 2 * ys.length ∧
      ∀ x ∈ ys, tally positive t x = a ∧ tally charge t x ≤ 2 * h * (a + w) := by
  refine ⟨xs.filter (fun x => decide (tally charge t x ≤ 2 * h * (a + w))),
    List.filter_sublist, half_short h a w t xs law
      (fun x hx => Nat.le_of_eq (finish x hx)) drops, ?_⟩
  intro x hx
  obtain ⟨mem, ok⟩ := List.mem_filter.mp hx
  exact ⟨finish x mem, of_decide_eq_true ok⟩

/-- The ceiling used when reserving disjoint covers. -/
def reserves (k t w : Nat) : Nat :=
  (32 * (k * w) + (t * t - 1)) / (t * t)

theorem reserves_bounds (k t w : Nat)
    (ht : 0 < t) (tk : t ≤ k) (tw : t ≤ w) :
    32 * (k * w) ≤ reserves k t w * (t * t) ∧
    reserves k t w * (t * t) ≤ 33 * (k * w) := by
  let d := t * t
  let n := 32 * (k * w) + (d - 1)
  have pos : 0 < d := Nat.mul_pos ht ht
  have small : d ≤ k * w := Nat.mul_le_mul tk tw
  have rem := Nat.mod_lt n pos
  have eq := Nat.mod_add_div n d
  rw [Nat.mul_comm d (n / d)] at eq
  change 32 * (k * w) ≤ n / d * d ∧ n / d * d ≤ 33 * (k * w)
  have expand : n = 32 * (k * w) + (d - 1) := rfl
  omega

/-- An explicit version of J = O(k (w/t)²). -/
theorem budget (k t a w : Nat)
    (ht : 0 < t) (tk : t ≤ k) (tw : t ≤ w) (aw : a ≤ w) :
    2 * reserves k t w * (a + w) * (t * t) ≤ 132 * k * (w * w) := by
  have h := (reserves_bounds k t w ht tk tw).2
  calc
    2 * reserves k t w * (a + w) * (t * t)
       = 2 * (reserves k t w * (t * t)) * (a + w) := by ac_rfl
    _ ≤ 2 * (33 * (k * w)) * (2 * w) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) (by omega)
    _ = 132 * k * (w * w) := by
          rw [show 132 = 2 * 33 * 2 by decide]
          ac_rfl

/-- If the initial population has at least half the ambient size N,
at least N/4 inputs remain available for the injective message count.
Every such input has exactly floor(t/2) positive answers. -/
theorem quarter_for_encoding (N k t w : Nat) (tree : Tree α) (xs : List α)
    (ht : 0 < t) (tk : t ≤ k) (tw : t ≤ w)
    (supply : N ≤ 2 * xs.length)
    (law : Posterior (reserves k t w) tree xs)
    (finish : ∀ x ∈ xs, tally positive tree x = t / 2)
    (drops : ∀ x ∈ xs, tally discarded tree x ≤ (reserves k t w - 1) * w) :
    ∃ (J : Nat) (ys : List α), J * (t * t) ≤ 132 * k * (w * w) ∧
      ys.Sublist xs ∧ N ≤ 4 * ys.length ∧
      ∀ x ∈ ys, tally positive tree x = t / 2 ∧ tally charge tree x ≤ J := by
  obtain ⟨ys, sub, lots, ok⟩ :=
    learn_half (reserves k t w) (t / 2) w tree xs law finish drops
  exact ⟨2 * reserves k t w * (t / 2 + w), ys, budget k t (t / 2) w ht tk tw
    (by omega), sub, by omega, ok⟩

end EqualUnions.Questions
