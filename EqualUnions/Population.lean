import Std

/-!
Population restriction, using integer weights and no real analysis.
The natural-number potential is |V|^(8q) * 2^(qM - sum of weights).
A violation of the one-step estimate gives a strictly shorter list
with at least the old potential. No maximizing oracle is assumed.
-/
namespace EqualUnions.Population
variable {X Y R : Type}

def total (xs : List X) (f : X → Nat) := (xs.map f).sum

@[simp] theorem nil_total (f : X → Nat) : total [] f = 0 := rfl
@[simp] theorem cons_total (x : X) (xs : List X) (f : X → Nat) :
    total (x::xs) f = f x + total xs f := rfl
@[simp] theorem total_zero (xs : List X) : total xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all
@[simp] theorem total_const (xs : List X) (c : Nat) :
    total xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [cons_total, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem total_add (xs : List X) (f g : X → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [cons_total, ih, cons_total, cons_total]; omega

theorem total_mul (xs : List X) (k : Nat) (f : X → Nat) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [cons_total, ih, cons_total, Nat.mul_add]

theorem total_le {xs : List X} {f g : X → Nat} (le : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [cons_total, cons_total]
    exact Nat.add_le_add (le x (by simp)) (ih fun y m => le y (by simp [m]))

theorem total_eq {xs : List X} {f g : X → Nat} (eq : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g :=
  Nat.le_antisymm (total_le fun x m => Nat.le_of_eq (eq x m))
    (total_le fun x m => Nat.le_of_eq (eq x m).symm)

theorem total_exchange (xs : List X) (ys : List Y) (f : X → Y → Nat) :
    total xs (fun x => total ys (f x)) =
      total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [cons_total]
    rw [total_add, ih]

theorem total_filter (xs : List X) (p : X → Bool) (f : X → Nat) :
    total (xs.filter p) f = total xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h, ih]

theorem indicator (xs : List X) (p : X → Bool) :
    total xs (fun x => if p x then 1 else 0) = (xs.filter p).length := by
  rw [← total_filter xs p (fun _ => 1), total_const, Nat.mul_one]

def cost (M t N h : Nat) := min M (Nat.log2 (1 + t*h/N))

theorem cost_lower (M t N h : Nat) :
    2^cost M t N h * N ≤ N+t*h := by
  have le : 2^cost M t N h ≤ 1+t*h/N :=
    (Nat.le_log2 (n:=1+t*h/N) (Nat.ne_of_gt (Nat.add_pos_left (by decide) _))).mp
      (Nat.min_le_right _ _)
  have aux := Nat.mul_le_mul_right N le
  rw [Nat.add_mul, Nat.one_mul] at aux
  exact Nat.le_trans aux (Nat.add_le_add_left (Nat.div_mul_le_self _ _) _)

theorem cost_upper (M t N h : Nat) (pos : 0 < N) (light : cost M t N h < M) :
    N+t*h < 2^(cost M t N h + 1) * N := by
  have eq : cost M t N h = Nat.log2 (1+t*h/N) := by unfold cost at *; omega
  rw [eq]
  have le := Nat.lt_log2_self (n := 1+t*h/N)
  rw [Nat.add_comm, ← Nat.div_lt_iff_lt_mul pos, Nat.add_div_right _ pos]
  omega

theorem cost_linear (M t N h : Nat) : cost M t N h * N ≤ t*h := by
  have aux := Nat.mul_le_mul_right N (Nat.lt_two_pow_self (n := cost M t N h))
  have bound := Nat.le_trans aux (cost_lower M t N h)
  rw [Nat.succ_mul] at bound
  omega

theorem cost_shrink {M t N h m g : Nat} (pos : 0 < m) (size : N ≤ 256*m)
    (subset : g ≤ h) (small : m ≤ N) : cost M t m g ≤ cost M t N h + 8 := by
  have npos := Nat.lt_of_lt_of_le pos small
  by_cases sm : cost M t N h < M
  · have aux : 2^cost M t m g * m < 2^(cost M t N h + 1 + 8) * m := by
      calc
        2^cost M t m g * m ≤ m + t*g := cost_lower _ _ _ _
        _ ≤ N+t*h := Nat.add_le_add small (Nat.mul_le_mul_left _ subset)
        _ < 2^(cost M t N h+1)*N := cost_upper M t N h npos sm
        _ ≤ 2^(cost M t N h+1+8) * m := by
          rw [Nat.pow_add 2 (cost M t N h+1) 8, Nat.mul_assoc (2^(cost M t N h + 1)) (2^8) m]
          exact Nat.mul_le_mul_left _ size
    apply Nat.le_of_not_gt
    intro large
    have bad := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (n:=2) (by decide)
      (show cost M t N h + 1 + 8 ≤ cost M t m g by omega))
    omega
  · unfold cost at *
    omega

variable (H : R → X → Bool) (rows : List R) (M t : Nat)

def weight (V : List X) (r : R) := cost M t V.length (V.filter (H r)).length
def weightSum (V : List X) := total rows (weight H M t V)
def newHits (rs : List R) (x : X) := (rs.filter fun r => H r x).length
def affordable (rs : List R) (x : X) : Bool :=
  decide (t * newHits H rs x ≤ 8*rows.length)

theorem sum_cap (V : List X) : weightSum H rows M t V ≤ rows.length*M := by
  unfold weightSum
  rw [← total_const rows M]
  exact total_le fun r _ => Nat.min_le_left _ _

theorem hits_identity (rs : List R) (W : List X) :
    total rs (fun r => (W.filter (H r)).length) = total W (newHits H rs) := by
  have eq := total_exchange rs W (fun r x => if H r x then 1 else 0)
  simp only [indicator] at eq
  exact eq

theorem sparse_cost (rs : List R) (W : List X) (pos : 0 < W.length)
    (few : ∀ x ∈ W, t * newHits H rs x ≤ 8*rows.length) :
    total rs (weight H M t W) ≤ 8*rows.length := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    W.length * total rs (weight H M t W) =
        total rs (fun r => W.length * weight H M t W r) := (total_mul _ _ _).symm
    _ ≤ total rs (fun r => t * (W.filter (H r)).length) := by
      apply total_le
      intro r _
      rw [Nat.mul_comm]
      exact cost_linear _ _ _ _
    _ = total W (fun x => t * newHits H rs x) := by
        rw [total_mul, hits_identity, total_mul]
    _ ≤ total W (fun _ => 8*rows.length) := total_le few
    _ = _ := total_const _ _

theorem split_total (p : R → Bool) (f : R → Nat) :
    total rows f = total (rows.filter p) f + total (rows.filter fun r => !(p r)) f := by
  rw [total_filter, total_filter, ← total_add]
  apply total_eq
  intro r _
  cases h : p r <;> simp

/-- A large cheap subset forces a weight drop of more than 64q. -/
theorem improve (V : List X) (p : R → Bool) (npos : 0 < V.length)
    (heavy : 80*rows.length < total (rows.filter p) (weight H M t V))
    (size : V.length ≤ 256 * (V.filter (affordable H rows t (rows.filter p))).length) :
    weightSum H rows M t (V.filter (affordable H rows t (rows.filter p))) +
      64*rows.length < weightSum H rows M t V := by
  let W := V.filter (affordable H rows t (rows.filter p))
  let rest := rows.filter (fun r => !(p r))
  have sm : W.Sublist V := List.filter_sublist
  have pos : 0 < W.length := by unfold W; omega
  have few : total (rows.filter p) (weight H M t W) ≤ 8*rows.length := by
    apply sparse_cost _ _ _ _ _ _ pos
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  have more : total rest (weight H M t W) ≤ total rest (weight H M t V)+8*rows.length := by
    have cap : total rest (weight H M t W) ≤
        total rest (fun r => weight H M t V r + 8) := by
      apply total_le
      intro r _
      exact cost_shrink pos size ((sm.filter (H r)).length_le) sm.length_le
    rw [total_add, total_const] at cap
    have small : rest.length ≤ rows.length := List.length_filter_le _ _
    omega
  change total rows (weight H M t W) + 64*rows.length < total rows (weight H M t V)
  rw [split_total rows p, split_total rows p (weight H M t V)]
  unfold rest at more
  omega

def Regular (V : List X) : Prop := ∀ p : R → Bool,
    80*rows.length < total (rows.filter p) (weight H M t V) →
    256 * (V.filter (affordable H rows t (rows.filter p))).length < V.length

def potential (V : List X) :=
  V.length^(8*rows.length) * 2^(rows.length*M-weightSum H rows M t V)

theorem regular_exists (xs : List X) (pos : 0 < xs.length) :
    ∃ V : List X, V.Sublist xs ∧ 0 < V.length ∧ Regular H rows M t V ∧
      potential H rows M t xs ≤ potential H rows M t V := by
  classical
  induction n : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    by_cases ok : Regular H rows M t xs
    · exact ⟨xs, List.Sublist.refl _, pos, ok, Nat.le_refl _⟩
    unfold Regular at ok
    obtain ⟨p, bad⟩ := Classical.not_forall.mp ok
    have heavy := Classical.byContradiction fun no => bad fun h => (no h).elim
    let W := xs.filter (affordable H rows t (rows.filter p))
    have size : xs.length ≤ 256*W.length := Nat.le_of_not_gt (fun small => bad fun _ => small)
    have drop := improve H rows M t xs p pos heavy size
    change weightSum H rows M t W + 64*rows.length < weightSum H rows M t xs at drop
    have sub : W.Sublist xs := List.filter_sublist
    have shorter : W.length < xs.length := by
      have le := sub.length_le
      apply Nat.lt_of_le_of_ne le
      intro eq
      rw [sub.eq_of_length eq] at drop
      omega
    obtain ⟨V, part, nonempty, done, gain⟩ :=
      ih W.length (by omega) W (by omega) rfl
    refine ⟨V, part.trans sub, nonempty, done, Nat.le_trans ?_ gain⟩
    have slack := sum_cap H rows M t xs
    unfold potential
    calc
      _ ≤ (2^8 * W.length)^(8*rows.length) *
          2^(rows.length*M-weightSum H rows M t xs) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size _)
      _ = W.length^(8*rows.length) *
          2^(64*rows.length + (rows.length*M-weightSum H rows M t xs)) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_add,
            show 8*(8*rows.length) = 64*rows.length by omega]
        ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

def level (n k : Nat) := Nat.log2 (n/k)

theorem level_bounds {n k : Nat} (pos : 0 < k) (big : k ≤ n) :
    2^level n k * k ≤ n ∧ n < 2^(level n k+1) * k := by
  have aux : 1 ≤ n/k := (Nat.le_div_iff_mul_le pos).mpr (by simpa using big)
  exact ⟨(Nat.le_div_iff_mul_le pos).mp (Nat.log2_self_le (by omega)),
    (Nat.div_lt_iff_lt_mul pos).mp Nat.lt_log2_self⟩

theorem find_population (xs : List X) (k : Nat) (qpos : 0 < rows.length)
    (kpos : 0 < k) (big : k ≤ xs.length) :
    ∃ V : List X, V.Sublist xs ∧ k ≤ V.length ∧ xs.length^7 * k ≤ V.length^8 ∧
      Regular H rows (level xs.length k) t V := by
  let M := level xs.length k
  let q := rows.length
  obtain ⟨V, sub, pos, ok, pot⟩ := regular_exists H rows M t xs (by omega)
  have first : (xs.length^8)^q ≤ (V.length^8 * 2^M)^q := by
    calc
      (xs.length^8)^q ≤ potential H rows M t xs := by
        unfold potential
        rw [← Nat.pow_mul]
        exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      _ ≤ potential H rows M t V := pot
      _ ≤ V.length^(8*q) * 2^(q*M) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
      _ = (V.length^8 * 2^M)^q := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm M]
  have lower : xs.length^8 ≤ V.length^8 * 2^M := by
    apply Nat.le_of_not_gt
    intro lt
    exact (Nat.not_lt_of_ge first) (Nat.pow_lt_pow_left lt (Nat.ne_of_gt qpos))
  have size : xs.length^7*k ≤ V.length^8 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < xs.length by omega)
    calc
      xs.length^7*k*xs.length = xs.length^8*k := by
        rw [Nat.pow_succ xs.length 7]
        ac_rfl
      _ ≤ V.length^8 * 2^M * k := Nat.mul_le_mul_right _ lower
      _ ≤ V.length^8 * xs.length := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (level_bounds kpos big).1
  have floorSize : k ≤ V.length := by
    apply Nat.le_of_not_gt
    intro lt
    have lim : k^8 ≤ V.length^8 :=
      Nat.le_trans (show k^8 ≤ xs.length^7*k by
        rw [Nat.pow_succ k 7]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left big _)) size
    exact (Nat.not_lt_of_ge lim) (Nat.pow_lt_pow_left lt (by decide))
  exact ⟨V, sub, floorSize, size, ok⟩

open Classical
noncomputable section

def hits (A : X → Prop) (r : R) : Prop := ∃ x, A x ∧ H r x = true
def missed (A : X → Prop) (r : R) : Bool := decide (¬hits H A r)
def heavy (V : List X) (A : X → Prop) : Prop :=
  80*rows.length < total (rows.filter (missed H A)) (weight H M t V)
def cheap (A : X → Prop) := affordable H rows t (rows.filter (missed H A))
def budget (A : X → Prop) := t * (rows.filter (missed H A)).length / (8*rows.length+1)
def add (A : X → Prop) (x : X) : X → Prop := fun y => y = x ∨ A y

theorem rare (V : List X) (reg : Regular H rows M t V) (big : 2*t ≤ V.length)
    (A : X → Prop) (P : List X) (sub : P.Sublist V) (long : V.length ≤ P.length + t)
    (bad : heavy H rows M t V A) :
    128 * (P.filter (cheap H rows t A)).length ≤ P.length := by
  have sparse : 256 * (V.filter (cheap H rows t A)).length < V.length :=
    reg (missed H A) bad
  have few := (sub.filter (cheap H rows t A)).length_le
  omega

theorem start : budget H rows t (fun _ => False) ≤ t/8 := by
  have small := List.length_filter_le (missed H (fun _ => False)) rows
  have lim := Nat.mul_le_mul_left t small
  let r := (rows.filter (missed H (fun _ => False))).length
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 8*rows.length+1 by omega)
  calc
    _ = (t*r/(8*rows.length+1)*(8*rows.length+1))*8 := by unfold budget r; ac_rfl
    _ ≤ t*r*8 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ t*rows.length*8 := Nat.mul_le_mul_right _ lim
    _ ≤ t*(8*rows.length+1) := by
      rw [Nat.mul_assoc, Nat.mul_comm rows.length, Nat.mul_add t]
      omega

theorem after_filter (A : X → Prop) (x : X) :
    rows.filter (missed H (add A x)) =
       (rows.filter (missed H A)).filter (fun r => !(H r x)) := by
  rw [List.filter_filter]
  apply congrArg (fun f => rows.filter f)
  funext r
  apply Bool.eq_iff_iff.mpr
  simp only [missed, hits, add, decide_eq_true_eq, Bool.and_eq_true,
    Bool.not_eq_true']
  constructor
  · intro none
    refine ⟨?_, ?_⟩
    · cases h : H r x with
      | false => rfl
      | true => exact (none ⟨x, Or.inl rfl, h⟩).elim
    · rintro ⟨y, ay, hy⟩
      exact none ⟨y, Or.inr ay, hy⟩
  · rintro ⟨new, old⟩ ⟨y, e | ay, hy⟩
    · subst y
      simp [hy] at new
    · exact old ⟨y, ay, hy⟩

theorem mono (V : List X) (A : X → Prop) (x : X) :
    heavy H rows M t V (add A x) → heavy H rows M t V A := by
  unfold heavy
  rw [after_filter, total_filter]
  intro high
  apply Nat.lt_of_lt_of_le high
  exact total_le (fun _ _ => by split <;> omega)

theorem paid (A : X → Prop) (x : X) :
    budget H rows t (add A x) + (if cheap H rows t A x then 0 else 1) ≤
      budget H rows t A := by
  let rs := rows.filter (missed H A)
  have eq : (rows.filter (missed H (add A x))).length + newHits H rs x = rs.length := by
    rw [after_filter]
    have aux := split_total rs (fun r => H r x) (fun _ => 1)
    simp only [total_const, Nat.mul_one] at aux
    unfold newHits
    exact (Nat.add_comm _ _).trans aux.symm
  let c := 8*rows.length+1
  let b := budget H rows t (add A x)
  have rem : b*c ≤ t * (rows.filter (missed H (add A x))).length := Nat.div_mul_le_self _ _
  have spent : (if cheap H rows t A x then 0 else 1)*c ≤ t*newHits H rs x := by
    unfold cheap affordable
    split
    · simp
    · rename_i no
      have h : ¬ t * newHits H rs x ≤ 8*rows.length := fun le => no (decide_eq_true le)
      unfold c
      omega
  apply (Nat.le_div_iff_mul_le (show 0 < c by unfold c; omega)).mpr
  rw [Nat.add_mul]
  have sum := Nat.add_le_add rem spent
  rw [← Nat.mul_add, eq] at sum
  exact sum

end
end EqualUnions.Population
