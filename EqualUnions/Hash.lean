import EqualUnions.Discard

/-!
# Sparse construction by averaging over finite hash families

A challenge is an ordered pair (A,B) of disjoint lists. We want a
bucket occupied by B and missed by A. We sample the labels occurring
on the B side of any challenge. Repetitions in this list and in the
list of challenges are harmless. Every averaging step is a finite sum.
-/

namespace EqualUnions.Hash

open Classical
noncomputable section

variable {X Y : Type}

/-! ## Finite sums -/

def total (xs : List X) (f : X → Nat) : Nat := (xs.map f).sum

theorem total_cons (x : X) (xs : List X) (f : X → Nat) :
    total (x :: xs) f = f x + total xs f := by simp [total]

theorem total_const (xs : List X) (c : Nat) :
    total xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem total_add (xs : List X) (f g : X → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [total_cons, total_cons, total_cons, ih]; omega

theorem total_mul (xs : List X) (f : X → Nat) (c : Nat) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [total_cons, total_cons, ih, Nat.mul_add]

theorem total_mono {xs : List X} {f g : X → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [total_cons, total_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem total_swap (xs : List X) (ys : List Y) (f : X → Y → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    rw [total_const, Nat.mul_zero]
  | cons x xs ih =>
    simp only [total_cons, total_add, ih]

theorem mean_witness (xs : List X) (f : X → Nat) (c : Nat)
    (nonempty : 0 < xs.length) (bound : total xs f ≤ xs.length * c) :
    ∃ x ∈ xs, f x ≤ c := by
  apply Classical.byContradiction
  intro none
  have all : ∀ x ∈ xs, c+1 ≤ f x := by
    intro x hx
    exact Nat.lt_of_not_ge (fun h => none ⟨x, hx, h⟩)
  have more := total_mono (xs := xs) (f := fun _ => c+1) all
  rw [total_const, Nat.mul_succ] at more
  omega

/-! ## Independent colors -/

def put (f : X → Y) (x : X) (color : Y) : X → Y :=
  fun z => if z = x then color else f z

private theorem put_twice (f : X → Y) (x : X) (c d : Y) :
    put (put f x c) x d = put f x d := by
  funext z
  by_cases eq : z = x <;> simp [put, eq]

private theorem put_comm {x y : X} (ne : x ≠ y) (f : X → Y) (c d : Y) :
    put (put f y c) x d = put (put f x d) y c := by
  funext z
  by_cases zx : z = x
  · subst z
    simp [put, ne]
  · simp [put, zx]

/-- A list of equiprobable functions. Labels may occur more than once
in the list of assignments. The last assignment to a label takes effect. -/
def trials (colors : List Y) (initial : X → Y) : List X → List (X → Y)
  | [] => [initial]
  | x :: xs => (trials colors initial xs).flatMap fun f => colors.map (put f x)

private theorem sum_append (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem total_expand (fs : List (X → Y)) (x : X) (colors : List Y) (F : (X → Y) → Nat) :
    total (fs.flatMap (fun f => colors.map (put f x))) F =
      total fs (fun f => total colors (fun c => F (put f x c))) := by
  induction fs with
  | nil => simp [total]
  | cons f fs ih =>
    rw [List.flatMap_cons, total_cons]
    unfold total at ih ⊢
    rw [List.map_append, sum_append, ih, List.map_map]
    rfl

theorem trials_length (colors : List Y) (initial : X → Y) (xs : List X) :
    (trials colors initial xs).length = colors.length ^ xs.length := by
  induction xs with
  | nil => simp [trials]
  | cons x xs ih =>
    have eq := total_expand (trials colors initial xs) x colors (fun _ => 1)
    simp only [total_const, Nat.mul_one] at eq
    rw [trials, eq, List.length_cons, Nat.pow_succ, ih]

/-- Averaging a fresh value of any sampled label preserves the law.
Both sides keep the common denominator as a factor. -/
theorem resample (colors : List Y) (initial : X → Y) (xs : List X)
    (x : X) (mem : x ∈ xs) (F : (X → Y) → Nat) :
    total (trials colors initial xs) (fun f => total colors (fun c => F (put f x c))) =
      colors.length * total (trials colors initial xs) F := by
  induction xs generalizing F with
  | nil => cases mem
  | cons y ys ih =>
    rw [trials, total_expand, total_expand]
    by_cases eq : x = y
    · subst y
      simp only [put_twice, total_const, total_mul]
    · have old : x ∈ ys := (List.mem_cons.mp mem).resolve_left eq
      have swap (f : X → Y) :
          total colors (fun c => total colors (fun d => F (put (put f y c) x d))) =
            total colors (fun d => total colors (fun c => F (put (put f x d) y c))) := by
        simp only [put_comm eq]
        exact total_swap colors colors (fun c d => F (put (put f x d) y c))
      simp only [swap]
      exact ih old (fun f => total colors (fun c => F (put f y c)))

/-! ## One challenge -/

def Bad (A B : List X) (f : X → Y) : Prop := ∀ x ∈ B, f x ∈ A.map f

def loss (A B : List X) (f : X → Y) : Nat := if Bad A B f then 1 else 0

theorem bad_put {A B : List X} {x : X} (out : x ∉ A) (fresh : x ∉ B)
    (f : X → Y) (c : Y) :
    Bad A (x :: B) (put f x c) ↔ c ∈ A.map f ∧ Bad A B f := by
  have same : A.map (put f x c) = A.map f := by
    apply List.map_congr_left
    intro y hy
    have ne : y ≠ x := fun eq => out (eq ▸ hy)
    simp [put, ne]
  have stable (y : X) (hy : y ∈ B) : put f x c y = f y := by
    have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
    simp [put, ne]
  unfold Bad
  rw [same]
  constructor
  · intro all
    refine ⟨by simpa [put] using all x (List.mem_cons_self ..), ?_⟩
    intro y hy
    rw [← stable y hy]
    exact all y (List.mem_cons.mpr (Or.inr hy))
  · rintro ⟨hit, other⟩ y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · simpa [put] using hit
    · rw [stable y mem]
      exact other y mem

theorem total_indicator (xs : List X) (p : X → Prop) [DecidablePred p] :
    total xs (fun x => if p x then 1 else 0) =
      (xs.filter (fun x => decide (p x))).length := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total_cons, ih]
    by_cases hx : p x <;> simp [hx, Nat.add_comm]

/-- With other values fixed, at most |A| colors can make the new label
collide. This step does not require distinct colors on A. -/
theorem local_loss {A B : List X} {x : X} (out : x ∉ A) (fresh : x ∉ B)
    (f : X → Y) {colors : List Y} (nd : colors.Nodup) :
    total colors (fun c => loss A (x :: B) (put f x c)) ≤ A.length * loss A B f := by
  by_cases bad : Bad A B f
  · let p : Y → Prop := fun c => c ∈ A.map f
    have eq : (fun c => loss A (x :: B) (put f x c)) =
        fun c => if p c then 1 else 0 := by
      funext c
      simp [loss, bad_put out fresh, bad, p]
    rw [eq, total_indicator colors p]
    rw [loss, if_pos bad, Nat.mul_one, ← List.length_map (f := f) (as := A)]
    apply Static.subsetLength (nd.filter _)
    intro c mem
    have hit : p c := of_decide_eq_true (List.mem_filter.mp mem).2
    exact hit
  · simp only [loss, bad_put out fresh, bad, and_false, if_false, total_const,
      Nat.mul_zero, Nat.le_refl]

/-- Each distinct label of B multiplies the failure probability by
at most one quarter. The label list xs may be much larger than B. -/
theorem one_challenge {A B xs : List X} {colors : List Y}
    (initial : X → Y) (unique : colors.Nodup) (number : colors.length = 4 * A.length)
    (positive : 0 < A.length) (sampled : B ⊆ xs) (nd : B.Nodup)
    (disjoint : ∀ x ∈ A, x ∉ B) :
    4 ^ B.length * total (trials colors initial xs) (loss A B) ≤
      (trials colors initial xs).length := by
  induction B with
  | nil =>
    have eq : loss A [] = (fun _ : X → Y => 1) := by funext f; simp [loss, Bad]
    rw [eq, total_const]
    simp
  | cons x B ih =>
    obtain ⟨fresh, uniqueB⟩ := List.nodup_cons.mp nd
    have prior := ih (fun {_} h => sampled (List.mem_cons.mpr (Or.inr h))) uniqueB
      (fun y hy mem => disjoint y hy (List.mem_cons.mpr (Or.inr mem)))
    have out : x ∉ A := fun mem => disjoint x mem (List.mem_cons_self ..)
    let fs := trials colors initial xs
    have step : 4 * total fs (loss A (x :: B)) ≤ total fs (loss A B) := by
      apply Nat.le_of_mul_le_mul_left _ positive
      rw [← Nat.mul_assoc, Nat.mul_comm A.length 4, ← number]
      unfold fs
      rw [← resample colors initial xs x (sampled (List.mem_cons_self ..)), ← total_mul]
      exact total_mono fun f _ => local_loss out fresh f unique
    rw [List.length_cons, Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ step) prior

/-! ## One function for many challenges -/

abbrev Pair (X : Type) := List X × List X

def pending (challenges : List (Pair X)) (f : X → Y) : List (Pair X) :=
  challenges.filter fun p => decide (Bad p.1 p.2 f)

theorem pending_mem {challenges : List (Pair X)} {p : Pair X} {f : X → Y} :
    p ∈ pending challenges f ↔ p ∈ challenges ∧ Bad p.1 p.2 f := by simp [pending]

private theorem pending_count (challenges : List (Pair X)) (f : X → Y) :
    (pending challenges f).length = total challenges (fun p => loss p.1 p.2 f) := by
  exact (total_indicator challenges (fun p => Bad p.1 p.2 f)).symm

/-- Averaging over the common sample space, with no claim of
independence between the failures of different challenges. -/
theorem average (challenges : List (Pair X)) (fs : List (X → Y)) (mult : Nat)
    (nonempty : 0 < fs.length)
    (bound : ∀ p ∈ challenges, mult * total fs (loss p.1 p.2) ≤ fs.length) :
    ∃ f : X → Y, mult * (pending challenges f).length ≤ challenges.length := by
  have est : total fs (fun f => mult * (pending challenges f).length) ≤
      fs.length * challenges.length := by
    rw [total_mul, Nat.mul_comm fs.length, ← total_const]
    simp only [pending_count]
    rw [total_swap fs challenges (fun f p => loss p.1 p.2 f), ← total_mul]
    exact total_mono bound
  obtain ⟨f, _, good⟩ := mean_witness fs _ _ nonempty est
  exact ⟨f, good⟩

theorem colors_distinct (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  have same := congrArg Fin.val eq
  rw [List.getElem_finRange, List.getElem_finRange] at same
  exact (Nat.ne_of_lt lt) same

def Valid (u k : Nat) (p : Pair X) : Prop :=
  p.1.Nodup ∧ p.2.Nodup ∧ (∀ x ∈ p.1, x ∉ p.2) ∧ p.1.length = u ∧ p.2.length = k-u

/-- A single function reduces the remaining list by a factor of 2^k.
Only right-hand labels need to be sampled. -/
theorem shrink (challenges : List (Pair X)) (u k : Nat)
    (pos : 0 < u) (room : 2*u ≤ k)
    (valid : ∀ p ∈ challenges, Valid u k p) :
    ∃ f : X → Fin (4*u), 2^k * (pending challenges f).length ≤ challenges.length := by
  let xs := challenges.flatMap Prod.snd
  let colors := List.finRange (4*u)
  let initial : X → Fin (4*u) := fun _ => ⟨0, by omega⟩
  have nonempty : 0 < (trials colors initial xs).length := by
    rw [trials_length]
    exact Nat.pow_pos (by simp [colors]; omega)
  apply average challenges _ (2^k) nonempty
  intro p mem
  obtain ⟨_, nd, disjoint, left, right⟩ := valid p mem
  have sampled : p.2 ⊆ xs := by
    intro x hx
    exact List.mem_flatMap.mpr ⟨p, mem, hx⟩
  have factor : 2 ^ k ≤ 4 ^ p.2.length := by
    rw [show 4 = 2 ^ 2 by decide, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_right _ factor)
    (one_challenge initial (colors_distinct _) (by simp [colors, left])
      (by omega) sampled nd disjoint)

/-! ## Iterate until no challenges remain -/

theorem iterate (challenges : List (Pair X)) (u k n : Nat)
    (pos : 0 < u) (room : 2*u ≤ k) (small : challenges.length < 2^(k*n))
    (valid : ∀ p ∈ challenges, Valid u k p) :
    ∃ fs : List (X → Fin (4*u)), fs.length = n ∧
      ∀ p ∈ challenges, ∃ f ∈ fs, ∃ x ∈ p.2, f x ∉ p.1.map f := by
  induction n generalizing challenges with
  | zero =>
    simp at small
    exact ⟨[], rfl, by simp [small]⟩
  | succ n ih =>
    obtain ⟨f, bound⟩ := shrink challenges u k pos room valid
    have next : (pending challenges f).length < 2^(k*n) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm] at small
      exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt bound small)
    obtain ⟨fs, size, solved⟩ := ih (pending challenges f) next
      (fun p mem => valid p (pending_mem.mp mem).1)
    refine ⟨f :: fs, by simp [size], ?_⟩
    intro p mem
    by_cases bad : Bad p.1 p.2 f
    · obtain ⟨g, hg, witness⟩ := solved p (pending_mem.mpr ⟨mem, bad⟩)
      exact ⟨g, List.mem_cons.mpr (Or.inr hg), witness⟩
    · refine ⟨f, List.mem_cons_self .., ?_⟩
      apply Classical.byContradiction
      intro none
      apply bad
      intro x hx
      exact Classical.byContradiction fun out => none ⟨x, hx, out⟩

/-- A final extra function pays for equality in the hypothesis on
the initial number of challenges. -/
theorem hashes (challenges : List (List X × List X)) (u k L : Nat)
    (pos : 0 < u) (room : 2*u ≤ k) (size : challenges.length ≤ 2^(k*L))
    (valid : ∀ p ∈ challenges, p.1.Nodup ∧ p.2.Nodup ∧ (∀ x ∈ p.1, x ∉ p.2) ∧
      p.1.length = u ∧ p.2.length = k-u) :
    ∃ fs : List (X → Fin (4*u)), fs.length = L+1 ∧
      ∀ p ∈ challenges, ∃ f ∈ fs, ∃ x ∈ p.2, f x ∉ p.1.map f := by
  apply iterate challenges u k (L+1) pos room _ valid
  apply Nat.lt_of_le_of_lt size
  exact Nat.pow_lt_pow_right (by decide) (by rw [Nat.mul_succ]; omega)

theorem hashes_append (challenges : List (List X × List X)) (u k L : Nat)
    (pos : 0 < u) (room : 2*u ≤ k) (size : challenges.length ≤ 2^(k*L))
    (valid : ∀ p ∈ challenges, (p.1 ++ p.2).Nodup ∧
      p.1.length = u ∧ p.2.length = k-u) :
    ∃ fs : List (X → Fin (4*u)), fs.length = L+1 ∧
      ∀ p ∈ challenges, ∃ f ∈ fs, ∃ x ∈ p.2, f x ∉ p.1.map f := by
  apply hashes challenges u k L pos room size
  intro p mem
  obtain ⟨nd, lens⟩ := valid p mem
  obtain ⟨left, right, apart⟩ := List.nodup_append.mp nd
  exact ⟨left, right, fun x hx hy => apart x hx x hy rfl, lens⟩

end

end EqualUnions.Hash
