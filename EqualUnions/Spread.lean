import EqualUnions.Hash
import EqualUnions.Growth
import EqualUnions.Tail

/-!
# Hashes spreading every w-set over more than r buckets

Use 1024r colors. For a fixed w-set the probability of occupying at
most r colors is at most bin(1024r,r) 1024^(-w) ≤ 2^(12r-10w).
We express the counts by integer inequalities, including the averaging
step that chooses the next hash on the remaining list of w-sets.
-/

namespace EqualUnions.Spread

open EqualUnions.Hash EqualUnions.Upper EqualUnions.Counting
open Classical
noncomputable section

variable {X Y : Type}

/-- Extend in the ambient order. The original list can have any order. -/
theorem extend {labels S : List X} {w : Nat} (domain : labels.Nodup)
    (inside : S ⊆ labels) (nd : S.Nodup) (small : S.length ≤ w)
    (fit : w ≤ labels.length) : ∃ A ∈ choose labels w, S ⊆ A := by
  by_cases exactSize : S.length = w
  · let selected := labels.filter (fun x => decide (x ∈ S))
    have sub : S ⊆ selected := by
      intro x hx
      exact List.mem_filter.mpr ⟨inside hx, decide_eq_true hx⟩
    have reverse : selected ⊆ S := by
      intro x hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    have len : selected.length = w := (Nat.le_antisymm
      (Static.subsetLength (domain.filter _) reverse) (Static.subsetLength nd sub)).trans exactSize
    refine ⟨selected, ?_, sub⟩
    rw [← len]
    exact choose_filtered _ _
  · have fresh : ∃ x ∈ labels, x ∉ S := by
      apply Classical.byContradiction
      intro no
      have rev : labels ⊆ S := by
        intro x mem
        exact Classical.byContradiction (fun out => no ⟨x, mem, out⟩)
      have bound := Static.subsetLength domain rev
      omega
    obtain ⟨x, hx, out⟩ := fresh
    have sub : x :: S ⊆ labels := by
      intro y mem
      rcases List.mem_cons.mp mem with rfl | hy
      · exact hx
      · exact inside hy
    obtain ⟨A, ha, larger⟩ := extend domain sub (List.nodup_cons.mpr ⟨out, nd⟩)
      (by rw [List.length_cons]; omega) fit
    exact ⟨A, ha, fun {_} hy => larger (List.mem_cons_of_mem _ hy)⟩
termination_by w - S.length
decreasing_by rw [List.length_cons]; omega

theorem palette_count (r : Nat) (pos : 0 < r) :
    bin (1024*r) r ≤ 2^(12*r) := by
  have ratio := compare_bin (1024*r) (2*r) r (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2*r)^r from Nat.pow_pos (by omega))
  calc
    (2*r)^r * bin (1024*r) r ≤ (2*(1024*r))^r * bin (2*r) r := ratio
    _ ≤ (2*r*1024)^r * 2^(2*r) :=
      Nat.mul_le_mul (Nat.le_of_eq (by rw [show 2*(1024*r) = 2*r*1024 by ac_rfl]))
        (Growth.bin_le _ _)
    _ = (2*r)^r * 2^(12*r) := by
      rw [Nat.mul_pow, Nat.mul_assoc, show 1024 = 2^10 by decide, ← Nat.pow_mul, ← Nat.pow_add,
        show 10*r+2*r=12*r by omega]

/-- A palette covers a sample if it contains all its colors. -/
def cost (S : List X) (T : List Y) (f : X → Y) : Nat :=
  if ∀ x ∈ S, f x ∈ T then 1 else 0

theorem local_cost {colors T : List Y} {x : X} {S : List X}
    (unique : colors.Nodup) (new : x ∉ S) (f : X → Y) :
    total colors (fun c => cost (x :: S) T (put f x c)) ≤ T.length * cost S T f := by
  have iff (c : Y) : (∀ y ∈ x :: S, put f x c y ∈ T) ↔
      c ∈ T ∧ ∀ y ∈ S, f y ∈ T := by
    have same (y : X) (hy : y ∈ S) : put f x c y = f y := by
      have ne : y ≠ x := fun eq => new (eq ▸ hy)
      simp [put, ne]
    constructor
    · intro all
      refine ⟨by simpa [put] using all x (List.mem_cons_self ..), ?_⟩
      intro y hy
      rw [← same y hy]
      exact all y (List.mem_cons_of_mem _ hy)
    · rintro ⟨h, rest⟩ y hy
      rcases List.mem_cons.mp hy with rfl | mem
      · simpa [put] using h
      · rw [same y mem]
        exact rest y mem
  by_cases good : ∀ y ∈ S, f y ∈ T
  · have eq : (fun c => cost (x :: S) T (put f x c)) = fun c => if c ∈ T then 1 else 0 := by
      funext c
      by_cases mem : c ∈ T
      · rw [cost, if_pos ((iff c).mpr ⟨mem, good⟩), if_pos mem]
      · rw [cost, if_neg (fun h => mem ((iff c).mp h).1), if_neg mem]
    rw [eq, total_indicator colors (fun c => c ∈ T), cost, if_pos good, Nat.mul_one]
    apply Static.subsetLength (unique.filter _)
    intro c mem
    exact of_decide_eq_true (List.mem_filter.mp mem).2
  · have empty : (fun c => cost (x :: S) T (put f x c)) = fun _ => 0 := by
      funext c
      rw [cost, if_neg (fun h => good ((iff c).mp h).2)]
    rw [empty, total_const, Nat.mul_zero]
    exact Nat.zero_le _

theorem palette {colors T : List Y} {S labels : List X}
    (initial : X → Y) (unique : colors.Nodup) (number : colors.length = 1024 * T.length)
    (pos : 0 < T.length) (sampled : S ⊆ labels) (nd : S.Nodup) :
    1024 ^ S.length * total (trials colors initial labels) (cost S T) ≤
      (trials colors initial labels).length := by
  induction S with
  | nil =>
    have eq : cost [] T = (fun _ : X → Y => 1) := by funext f; simp [cost]
    rw [eq, total_const]
    simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have prior := ih (fun {_} h => sampled (List.mem_cons_of_mem _ h)) tail
    let fs := trials colors initial labels
    have step : 1024 * total fs (cost (x :: xs) T) ≤ total fs (cost xs T) := by
      apply Nat.le_of_mul_le_mul_left _ pos
      rw [← Nat.mul_assoc, Nat.mul_comm T.length 1024, ← number]
      unfold fs
      rw [← resample colors initial labels x (sampled (List.mem_cons_self ..)), ← total_mul]
      exact total_mono fun f _ => local_cost unique fresh f
    rw [List.length_cons, Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ step) prior

/-- Bucket tests and occupancy counts, later used as actual time slots. -/
def cell (f : X → Y) (c : Y) (x : X) : Bool := decide (f x = c)

def count (f : X → Y) (S : List X) (c : Y) : Nat := (S.filter (cell f c)).length

def used (colors : List Y) (f : X → Y) (S : List X) : List Y :=
  colors.filter (fun c => decide (0 < count f S c))

theorem used_mem {colors : List Y} {f : X → Y} {S : List X} {c : Y} :
    c ∈ used colors f S ↔ c ∈ colors ∧ 0 < count f S c := by simp [used]

private theorem summand {ys : List Y} {y : Y} (mem : y ∈ ys) (F : Y → Nat) :
    F y ≤ total ys F := by
  induction ys with
  | nil => cases mem
  | cons z zs ih =>
    rw [total_cons]
    rcases List.mem_cons.mp mem with rfl | hit
    · omega
    · have h := ih hit
      omega

def failed (colors : List Y) (r : Nat) (S : List X) (f : X → Y) : Nat :=
  if (used colors f S).length ≤ r then 1 else 0

private theorem covered {colors : List Y} {r : Nat} (S : List X) (f : X → Y)
    (complete : ∀ y, y ∈ colors) (nd : colors.Nodup) (fit : r ≤ colors.length) :
    failed colors r S f ≤ total (choose colors r) (fun T => cost S T f) := by
  by_cases small : (used colors f S).length ≤ r
  · obtain ⟨T, mem, sub⟩ := extend nd (fun {_} _ => complete _) (nd.filter _) small fit
    have hits : ∀ x ∈ S, f x ∈ T := by
      intro x hx
      apply sub
      exact used_mem.mpr ⟨complete _, List.length_pos_of_mem
        (List.mem_filter.mpr ⟨hx, by simp [cell]⟩)⟩
    have h := summand mem (fun T => cost S T f)
    rw [cost, if_pos hits] at h
    rw [failed, if_pos small]
    exact h
  · rw [failed, if_neg small]
    exact Nat.zero_le _

/-- A union bound over all palettes of size r. The inequality on
the two numeric parameters ensures failure probability at most 2^(-w). -/
theorem single_set {colors : List Y} {S labels : List X} {r w : Nat}
    (initial : X → Y) (unique : colors.Nodup) (complete : ∀ y, y ∈ colors)
    (number : colors.length = 1024 * r) (pos : 0 < r)
    (sampled : S ⊆ labels) (nd : S.Nodup) (size : S.length = w)
    (limit : 12*r + w ≤ 10*w) :
    2^w * total (trials colors initial labels) (failed colors r S) ≤
      (trials colors initial labels).length := by
  let fs := trials colors initial labels
  let palettes := choose colors r
  have each : ∀ T ∈ palettes, 1024^w * total fs (cost S T) ≤ fs.length := by
    intro T ht
    have len := (Tail.mem_choose.mp ht).2
    rw [← size]
    exact palette initial unique (by omega) (by omega) sampled nd
  have all : 1024^w * total fs (failed colors r S) ≤ 2^(12*r) * fs.length := by
    have fit : r ≤ colors.length := by omega
    calc
      1024^w * total fs (failed colors r S)
          ≤ 1024^w * total fs (fun f => total palettes (fun T => cost S T f)) :=
        Nat.mul_le_mul_left _ (total_mono fun f _ => covered S f complete unique fit)
      _ = total palettes (fun T => 1024^w * total fs (cost S T)) := by
        rw [total_swap fs palettes (fun f T => cost S T f), total_mul]
      _ ≤ total palettes (fun _ => fs.length) := total_mono each
      _ = bin (1024*r) r * fs.length := by
        rw [total_const, show palettes.length = bin (1024*r) r by
          rw [show palettes = choose colors r by rfl, choose_length, number]]
      _ ≤ _ := Nat.mul_le_mul_right _ (palette_count r pos)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (12*r))
  rw [← Nat.mul_assoc, ← Nat.pow_add]
  apply Nat.le_trans _ all
  apply Nat.mul_le_mul_right
  rw [show 1024 = 2^10 by decide, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) limit

/-- Demand spreading only on a given list of w-sets, allowing
arbitrary multiplicities in the list. -/
theorem many_sets {colors : List Y} {labels : List X} {r w : Nat}
    (initial : X → Y) (unique : colors.Nodup) (complete : ∀ y, y ∈ colors)
    (number : colors.length = 1024 * r) (pos : 0 < r)
    (domain : labels.Nodup) (limit : 12*r + w ≤ 10*w)
    (sets : List (List X)) (n : Nat) (size : sets.length < 2^(w*n))
    (valid : sets ⊆ choose labels w) :
    ∃ fs : List (X → Y), fs.length = n ∧
      ∀ S ∈ sets, ∃ f ∈ fs, r < (used colors f S).length := by
  induction n generalizing sets with
  | zero =>
    simp at size
    exact ⟨[], rfl, by simp [size]⟩
  | succ n ih =>
    let fs := trials colors initial labels
    let left := fun f => sets.filter (fun S => decide ((used colors f S).length ≤ r))
    have countLeft (f : X → Y) :
        (left f).length = total sets (fun S => failed colors r S f) :=
      (total_indicator sets (fun S => (used colors f S).length ≤ r)).symm
    have bound : total fs (fun f => 2^w * (left f).length) ≤ fs.length * sets.length := by
      rw [total_mul, Nat.mul_comm fs.length, ← total_const]
      simp only [countLeft]
      rw [total_swap fs sets (fun f S => failed colors r S f), ← total_mul]
      apply total_mono
      intro S hs
      obtain ⟨sub, len⟩ := Tail.mem_choose.mp (valid hs)
      exact single_set initial unique complete number pos sub.subset (domain.sublist sub) len limit
    have nonempty : 0 < fs.length := by
      unfold fs
      rw [trials_length]
      exact Nat.pow_pos (by omega)
    obtain ⟨f, _, fewer⟩ := mean_witness fs _ _ nonempty bound
    have short : (left f).length < 2^(w*n) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm] at size
      exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt fewer size)
    obtain ⟨gs, count, spread⟩ := ih (left f) short
      (fun {_} mem => valid (List.mem_filter.mp mem).1)
    refine ⟨f :: gs, by simp [count], ?_⟩
    intro S mem
    by_cases bad : (used colors f S).length ≤ r
    · obtain ⟨g, hg, enough⟩ := spread S (List.mem_filter.mpr ⟨mem, decide_eq_true bad⟩)
      exact ⟨g, List.mem_cons_of_mem _ hg, enough⟩
    · exact ⟨f, List.mem_cons_self .., Nat.lt_of_not_ge bad⟩

theorem complete_fin (q : Nat) (i : Fin q) : i ∈ List.finRange q :=
  List.mem_iff_getElem.mpr ⟨i.val, by simp, by rw [List.getElem_finRange]; rfl⟩

/-- With s/2 ≤ w ≤ s, the number of functions only depends on the
dyadic upper bound on n/s. -/
theorem family (labels : List X) (s w r L : Nat) (domain : labels.Nodup)
    (pos : 0 < r) (limit : 12*r + w ≤ 10*w)
    (half : s ≤ 2*w) (scale : labels.length ≤ 2^L*s) :
    ∃ fs : List (X → Fin (1024*r)), fs.length = 6+2*L ∧
      ∀ S ∈ choose labels w, ∃ f ∈ fs, r < (used (List.finRange (1024*r)) f S).length := by
  have scale' : labels.length ≤ 2^(L+1)*w := by
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans scale (Nat.mul_le_mul_left _ half)
  have strict : (choose labels w).length < 2^(w*(6+2*L)) := by
    rw [choose_length]
    have cmp := Growth.challenge_count _ _ _ scale'
    have base := Nat.le_mul_of_pos_right (bin labels.length w) (Nat.two_pow_pos w)
    apply Nat.lt_of_le_of_lt (Nat.le_trans base cmp)
    apply Nat.pow_lt_pow_right (by decide)
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  exact many_sets (fun _ => ⟨0, by omega⟩) (colors_distinct _) (complete_fin _)
    List.length_finRange pos domain limit _ _ strict (fun {_} h => h)

end

end EqualUnions.Spread
