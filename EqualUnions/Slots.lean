import EqualUnions.Spread
import EqualUnions.Thin

/-!
# Halving with fixed bucket schedules

For d ≥ 2, spread a half-set over more than floor(s/(d+1)) buckets.
They cannot all be overloaded. For d = 1, spread the whole s-set over
more than 3s/4 buckets. More than half its stations then occupy singleton
buckets. Both constructions work for every subset chosen in advance
or retrospectively from the survivors of the whole stage.
-/

namespace EqualUnions.Slots

open EqualUnions.Thin EqualUnions.Spread EqualUnions.Hash
open Classical
noncomputable section
variable {X Y : Type}

private theorem filter_size {B A : List X} (nd : B.Nodup) (sub : B ⊆ A) (slot : X → Bool) :
    (B.filter slot).length ≤ (A.filter slot).length := by
  apply Static.subsetLength (nd.filter _)
  intro x mem
  obtain ⟨hx, hit⟩ := List.mem_filter.mp mem
  exact List.mem_filter.mpr ⟨sub hx, hit⟩

private theorem single_color {colors : List Y} (nd : colors.Nodup)
    (all : ∀ c, c ∈ colors) (y : Y) :
    total colors (fun c => if y = c then 1 else 0) = 1 := by
  rw [total_indicator colors (fun c => y = c)]
  let hits := colors.filter (fun c => decide (y = c))
  have pos : 0 < hits.length := List.length_pos_of_mem
    (List.mem_filter.mpr ⟨all y, by simp⟩)
  have low : hits.length ≤ [y].length := by
    apply Static.subsetLength (nd.filter _)
    intro c hc
    exact List.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp hc).2).symm
  change hits.length = 1
  simp at low
  omega

theorem count_sum {colors : List Y} (nd : colors.Nodup) (all : ∀ c, c ∈ colors)
    (f : X → Y) (A : List X) : total colors (count f A) = A.length := by
  have eq : count f A = fun c => total A (fun x => if f x = c then 1 else 0) := by
    funext c
    exact (total_indicator A (fun x => f x = c)).symm
  rw [eq, total_swap colors A (fun c x => if f x = c then 1 else 0)]
  simp only [single_color nd all, total_const, Nat.mul_one]

private theorem occupied_sum (colors : List Y) (f : X → Y) (A : List X) :
    total colors (fun c => if 0 < count f A c then 1 else 0) = (used colors f A).length :=
  total_indicator colors (fun c => 0 < count f A c)

/-- When every occupied bucket of W is overloaded on A, there
are at most floor(|A|/(d+1)) such buckets. -/
theorem heavy_half {colors : List Y} (nd : colors.Nodup) (all : ∀ c, c ∈ colors)
    (f : X → Y) (A W : List X) (d : Nat)
    (blocked : ∀ c, 0 < count f W c → d < count f A c) :
    (used colors f W).length ≤ A.length/(d+1) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < d+1)).mpr
  rw [Nat.mul_comm, ← occupied_sum, ← total_mul, ← count_sum nd all f A]
  apply total_mono
  intro c _
  by_cases hit : 0 < count f W c
  · rw [if_pos hit, Nat.mul_one]
    exact blocked c hit
  · rw [if_neg hit, Nat.mul_zero]
    exact Nat.zero_le _

/-- The singleton case. At each color c, twice its occupancy on A
covers both two units for a nonempty color and the occupancy on W.
This uses that a singleton bucket of A must miss W. -/
theorem heavy_single {colors : List Y} (nd : colors.Nodup) (all : ∀ c, c ∈ colors)
    (f : X → Y) (A W : List X) (unique : W.Nodup) (sub : W ⊆ A)
    (blocked : ∀ c, 0 < count f W c → 1 < count f A c) :
    2 * (used colors f A).length + W.length ≤ 2 * A.length := by
  rw [← occupied_sum, ← count_sum nd all f W, ← count_sum nd all f A,
    ← total_mul, ← total_add, ← total_mul]
  apply total_mono
  intro c _
  have atMost : count f W c ≤ count f A c := filter_size unique sub _
  have over := blocked c
  split <;> omega

/-- A public stage meets each given half-set W in a slot that
is successful even relative to the entire s-set A. -/
def Selector (slots : List (X → Bool)) (s d : Nat) : Prop :=
  ∀ A W : List X, A.Nodup → A.length = s → W.Nodup → W ⊆ A → W.length = (s+1)/2 →
    ∃ slot ∈ slots, ∃ x ∈ W, slot x = true ∧ (A.filter slot).length ≤ d

private theorem ordered {labels S : List X} {w : Nat}
    (domain : labels.Nodup) (all : ∀ x, x ∈ labels)
    (nd : S.Nodup) (size : S.length = w) :
    ∃ A ∈ Upper.choose labels w, A ⊆ S := by
  let A := labels.filter fun x => decide (x ∈ S)
  have sub : S ⊆ A := by
    intro x hx
    exact List.mem_filter.mpr ⟨all x, decide_eq_true hx⟩
  have rev : A ⊆ S := by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  have len : A.length = w := (Nat.le_antisymm
    (Static.subsetLength (domain.filter _) rev) (Static.subsetLength nd sub)).trans size
  refine ⟨A, ?_, rev⟩
  rw [← len]
  exact Upper.choose_filtered _ _

def batches (colors : List Y) (fs : List (X → Y)) : List (X → Bool) :=
  fs.flatMap fun f => colors.map (cell f)

theorem batches_length (colors : List Y) (fs : List (X → Y)) :
    (batches colors fs).length = fs.length * colors.length := by
  unfold batches
  induction fs with
  | nil => simp
  | cons f fs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih,
      Nat.succ_mul, Nat.add_comm]

private theorem missed {colors : List Y} {fs : List (X → Y)} {f : X → Y}
    {A W : List X} {d : Nat} (all : ∀ c, c ∈ colors) (mem : f ∈ fs)
    (absent : ¬ ∃ slot ∈ batches colors fs, ∃ x ∈ W,
      slot x = true ∧ (A.filter slot).length ≤ d) :
    ∀ c, 0 < count f W c → d < count f A c := by
  intro c tx
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos tx)
  obtain ⟨hw, hit⟩ := List.mem_filter.mp hx
  have listed : cell f c ∈ batches colors fs :=
    List.mem_flatMap.mpr ⟨f, mem, List.mem_map.mpr ⟨c, all c, rfl⟩⟩
  exact Nat.lt_of_not_ge fun small => absent ⟨_, listed, x, hw, hit, small⟩

private theorem parameters (s d : Nat) (pos : 0 < d) (ds : d < s) :
    ∃ r w, 0 < r ∧ r*d ≤ s ∧ 12*r+w ≤ 10*w ∧ s ≤ 2*w ∧
      (d = 1 → r = 3*s/4 ∧ w = s) ∧
      (d ≠ 1 → r = s/(d+1) ∧ w = (s+1)/2) := by
  by_cases one : d = 1
  · subst d
    refine ⟨3*s/4, s, ?_⟩
    rw [Nat.mul_one]
    omega
  · have low := Nat.div_pos ds (by omega : 0 < d+1)
    have hi := Nat.div_mul_le_self s (d+1)
    have cheap := Nat.le_trans (Nat.mul_le_mul_left (s/(d+1))
      (show d ≤ d+1 by omega)) hi
    have cheap' := Nat.le_trans (Nat.mul_le_mul_left (s/(d+1))
      (show 3 ≤ d+1 by omega)) hi
    refine ⟨s/(d+1), (s+1)/2, low, cheap, by omega, by omega, ?_, fun _ => ⟨rfl, rfl⟩⟩
    intro eq
    exact (one eq).elim

/-- One batch per color for each of the shared hash functions. -/
theorem selector (labels : List X) (s d L : Nat)
    (allX : ∀ x, x ∈ labels) (domain : labels.Nodup)
    (pos : 0 < d) (ds : d < s) (scale : labels.length ≤ 2^L * s) :
    ∃ slots : List (X → Bool), slots.length * d ≤ 1024*s*(6+2*L) ∧ Selector slots s d := by
  obtain ⟨r, w, positive, budget, limit, half, single, multi⟩ := parameters s d pos ds
  obtain ⟨fs, len, good⟩ := family labels s w r L domain positive limit half scale
  let colors := List.finRange (1024*r)
  have nd : colors.Nodup := colors_distinct _
  have all : ∀ c, c ∈ colors := complete_fin _
  have expand (S : List X) (unique : S.Nodup) (size : S.length = w) :
      ∃ f ∈ fs, r < (used colors f S).length := by
    obtain ⟨A, ha, sub⟩ := ordered domain allX unique size
    obtain ⟨f, mem, enough⟩ := good A ha
    have uniq := domain.sublist (Tail.mem_choose.mp ha).1
    refine ⟨f, mem, Nat.lt_of_lt_of_le enough (Static.subsetLength (nd.filter _) ?_)⟩
    intro c hc
    have hit := (used_mem.mp hc).2
    exact used_mem.mpr ⟨all c, Nat.lt_of_lt_of_le hit (filter_size uniq sub _)⟩
  refine ⟨batches colors fs, ?_, ?_⟩
  · rw [batches_length, len, show colors.length = 1024*r from List.length_finRange]
    calc
      (6+2*L) * (1024*r) * d = 1024*(r*d)*(6+2*L) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ budget)
  · intro A W uniq size distinct part halfSize
    apply Classical.byContradiction
    intro absent
    by_cases one : d = 1
    · obtain ⟨cutoff, eq⟩ := single one
      obtain ⟨f, mem, spread⟩ := expand A uniq (size.trans eq.symm)
      have over := missed all mem absent
      rw [one] at over
      have few := heavy_single nd all f A W distinct part over
      omega
    · obtain ⟨cutoff, eq⟩ := multi one
      obtain ⟨f, mem, spread⟩ := expand W distinct (halfSize.trans eq.symm)
      have few := heavy_half nd all f A W d (missed all mem absent)
      rw [size, ← cutoff] at few
      omega

private theorem serve_sublist (slot : X → Bool) (S : List X) (d : Nat) :
    (serve d slot S).Sublist S := by
  unfold serve
  split
  · exact List.filter_sublist
  · exact List.Sublist.refl _

theorem run_sublist (slots : List (X → Bool)) (S : List X) (d : Nat) :
    (run d slots S).Sublist S := by
  induction slots generalizing S with
  | nil => exact List.Sublist.refl _
  | cons slot rest ih =>
    exact (ih (serve d slot S)).trans (serve_sublist slot S d)

theorem run_append (xs ys : List (X → Bool)) (S : List X) (d : Nat) :
    run d (xs ++ ys) S = run d ys (run d xs S) := by
  induction xs generalizing S with
  | nil => rfl
  | cons x xs ih => exact ih (serve d x S)

/-- A survivor scheduled in a slot must have faced an overload.
The initial set in the stage is large enough to witness that overload. -/
theorem survives {slots : List (X → Bool)} {S : List X} {d : Nat}
    {slot : X → Bool} {x : X} (unique : S.Nodup)
    (listed : slot ∈ slots) (still : x ∈ run d slots S) (tx : slot x = true) :
    d < (S.filter slot).length := by
  induction slots generalizing S with
  | nil => cases listed
  | cons head rest ih =>
    rw [run] at still
    have part := serve_sublist head S d
    rcases List.mem_cons.mp listed with rfl | later
    · have left := (run_sublist rest (serve d slot S) d).subset still
      apply Nat.lt_of_not_ge
      intro ok
      rw [serve, if_pos ok] at left
      have silent := (List.mem_filter.mp left).2
      simp [tx] at silent
    · exact Nat.lt_of_lt_of_le (ih (unique.sublist part) later still)
        (filter_size (unique.sublist part) part.subset _)

/-- Retrospectively choose the half-set from the surviving stations. -/
theorem halve {slots : List (X → Bool)} {s d : Nat} (labels : List X)
    (allX : ∀ x, x ∈ labels) (domain : labels.Nodup) (fit : s ≤ labels.length)
    (stage : Selector slots s d) (S : List X) (unique : S.Nodup) (small : S.length ≤ s) :
    (run d slots S).length ≤ s/2 := by
  obtain ⟨A, ha, part⟩ := Spread.extend domain (fun {_} _ => allX _) unique small fit
  obtain ⟨sub, size⟩ := Tail.mem_choose.mp ha
  let active := run d slots S
  have less : active.Sublist S := run_sublist slots S d
  apply Nat.le_of_not_lt
  intro many
  have enough : (s+1)/2 ≤ active.length := by unfold active; omega
  let W := active.take ((s+1)/2)
  have smaller : W.Sublist active := List.take_sublist _ _
  have contained := smaller.trans less
  obtain ⟨slot, listed, x, survivor, tx, safe⟩ :=
    stage A W (domain.sublist sub) size (unique.sublist contained)
      (fun {_} h => part (contained.subset h)) (List.length_take_of_le enough)
  have large := survives unique listed (smaller.subset survivor) tx
  have below := filter_size unique part slot
  omega

/-- The slack of five in the logarithmic factor pays for all later
stages. After replacing s by floor(s/2) the exponent L increases by two. -/
private theorem amortize (s L : Nat) :
    1024*s*(6+2*L) + 4096*(s/2)*(L+2+5) ≤ 4096*s*(L+5) := by
  have frac : 4096*(s/2) ≤ 2048*s := by omega
  have bound := Nat.mul_le_mul_right (L+2+5) frac
  apply Nat.le_trans (Nat.add_le_add_left bound _)
  rw [Nat.mul_comm 1024 s, Nat.mul_comm 2048 s, Nat.mul_comm 4096 s,
      Nat.mul_assoc s 1024, Nat.mul_assoc s 2048, Nat.mul_assoc s 4096, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem stages (labels : List X) (s d L : Nat)
    (allX : ∀ x, x ∈ labels) (domain : labels.Nodup)
    (pos : 0 < d) (ratio : d ≤ 2*s)
    (fit : s ≤ labels.length) (scale : labels.length ≤ 2^L * s) :
    ∃ slots : List (X → Bool), slots.length * d ≤ 4096*s*(L+5) ∧
      ∀ S : List X, S.Nodup → S.length ≤ s → run d slots S = [] := by
  by_cases done : s ≤ d
  · let final : X → Bool := fun _ => true
    refine ⟨[final], ?_, ?_⟩
    · have ample := Nat.le_mul_of_pos_right (4096*s) (by omega : 0 < L+5)
      rw [List.length_cons, List.length_nil, Nat.one_mul]
      omega
    · intro S _ size
      have small : (S.filter final).length ≤ d :=
        Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans size done)
      rw [run, serve, if_pos small, run]
      simp [final]
  · obtain ⟨batch, cost, first⟩ := selector labels s d L allX domain pos (by omega) scale
    have scale' : labels.length ≤ 2^(L+2) * (s/2) := by
      rw [Nat.pow_add, Nat.mul_assoc]
      exact Nat.le_trans scale (Nat.mul_le_mul_left _ (by omega))
    obtain ⟨rest, future, clears⟩ := stages labels (s/2) d (L+2) allX domain pos
      (by omega) (by omega) scale'
    refine ⟨batch ++ rest, ?_, ?_⟩
    · rw [List.length_append, Nat.add_mul]
      exact Nat.le_trans (Nat.add_le_add cost future) (amortize s L)
    · intro S unique small
      rw [run_append]
      exact clears _ (unique.sublist (run_sublist _ _ _))
        (halve labels allX domain fit first S unique small)
termination_by s
decreasing_by omega

/-- A single fixed schedule works for every active set of size at most k. -/
theorem upper (labels : List X) (k d L : Nat)
    (allX : ∀ x, x ∈ labels) (domain : labels.Nodup)
    (pos : 0 < d) (dk : d < k) (fits : k ≤ labels.length) (scale : labels.length ≤ 2^L * k) :
    ∃ slots : List (X → Bool), slots.length * d ≤ 32768*k*(L+1) ∧
      ∀ S : List X, S.Nodup → S.length ≤ k → run d slots S = [] := by
  obtain ⟨slots, cost, clears⟩ := stages labels k d L allX domain pos (by omega) fits scale
  refine ⟨slots, Nat.le_trans cost ?_, clears⟩
  rw [Nat.mul_comm 4096 k, Nat.mul_comm 32768 k, Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end

end EqualUnions.Slots
