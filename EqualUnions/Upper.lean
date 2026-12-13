import EqualUnions.Bridge
import EqualUnions.Counting

/-!
# Counting the admissible encodings

For a fixed list of available labels and a bound on the number of
questions, the two payload sets can be enumerated by cardinality.
The total length of their lists is exactly the number of deletions.
After combining this enumeration with the list of possible headers,
Vandermonde's identity cancels the cost of the marked labels.
-/

namespace EqualUnions.Upper

open EqualUnions.Bridge EqualUnions.Counting

variable {X R Y : Type}

/-- Enumerate all subsequences of prescribed length, in ambient order. -/
def choose : List X → Nat → List (List X)
  | [], 0 => [[]]
  | [], _+1 => []
  | _ :: _, 0 => [[]]
  | x :: xs, k+1 =>
      (choose xs k).map (fun ys => x :: ys) ++ choose xs (k+1)

theorem choose_length (xs : List X) (k : Nat) :
    (choose xs k).length = bin xs.length k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [choose, bin]
  | cons x xs ih =>
    cases k with
    | zero => simp [choose]
    | succ k => simp [choose, bin, ih]

theorem choose_filtered (p : X → Bool) (xs : List X) :
    xs.filter p ∈ choose xs (xs.filter p).length := by
  induction xs with
  | nil => simp [choose]
  | cons x xs ih =>
    cases hx : p x with
    | true =>
      simp only [List.filter, hx, List.length_cons, choose]
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_, ih, rfl⟩))
    | false =>
      have same : (x :: xs).filter p = xs.filter p := by simp [hx]
      rw [same]
      cases len : (xs.filter p).length with
      | zero =>
        have empty : xs.filter p = [] := List.length_eq_zero_iff.mp len
        simp [empty, choose]
      | succ k =>
        rw [len] at ih
        exact List.mem_append.mpr (Or.inr ih)

def pairs (xs : List X) (ys : List Y) : List (X × Y) :=
  xs.flatMap fun x => ys.map (fun y => (x, y))

theorem pairs_length (xs : List X) (ys : List Y) :
    (pairs xs ys).length = xs.length * ys.length := by
  unfold pairs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      Nat.succ_mul, ih, Nat.add_comm]

theorem paired {xs : List X} {ys : List Y} {x : X} {y : Y}
    (hx : x ∈ xs) (hy : y ∈ ys) : (x, y) ∈ pairs xs ys :=
  List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

def combine (f : Nat → List X) (g : Nat → List Y) : Nat → List (X × Y)
  | 0 => pairs (f 0) (g 0)
  | a+1 => pairs (f 0) (g (a+1)) ++ combine (fun z => f (z+1)) g a

theorem combine_length (f : Nat → List X) (g : Nat → List Y) (a : Nat) :
    (combine f g a).length =
      convolution (fun z => (f z).length) (fun z => (g z).length) a := by
  induction a generalizing f with
  | zero => exact pairs_length _ _
  | succ a ih => rw [combine, List.length_append, pairs_length, ih, convolution]

theorem combined {f : Nat → List X} {g : Nat → List Y} {z p : Nat} {x : X} {y : Y}
    (hx : x ∈ f z) (hy : y ∈ g p) : (x,y) ∈ combine f g (z+p) := by
  induction z generalizing f with
  | zero =>
    rw [Nat.zero_add]
    cases p with
    | zero => exact paired hx hy
    | succ n => exact List.mem_append.mpr (Or.inl (paired hx hy))
  | succ z ih =>
    rw [Nat.succ_add, combine]
    exact List.mem_append.mpr (Or.inr (ih (f := fun i => f (i+1)) hx))

/-- Joining the two lists with disjoint tags counts their total size
without any assumption that label values differ from position values. -/
def tagged : List X → List Nat → List (X ⊕ Nat)
  | [], ps => ps.map Sum.inr
  | x :: xs, ps => Sum.inl x :: tagged xs ps

theorem tagged_length (xs : List X) (ps : List Nat) :
    (tagged xs ps).length = xs.length + ps.length := by
  induction xs with
  | nil => simp [tagged]
  | cons x xs ih => simp [tagged, ih, Nat.succ_add]

theorem left_mem (xs : List X) (ps : List Nat) (x : X) :
    Sum.inl x ∈ tagged xs ps ↔ x ∈ xs := by
  induction xs <;> simp_all [tagged]

theorem right_mem (xs : List X) (ps : List Nat) (i : Nat) :
    Sum.inr i ∈ tagged xs ps ↔ i ∈ ps := by
  induction xs <;> simp_all [tagged]

theorem tagged_nodup {xs : List X} {ps : List Nat} (nd : xs.Nodup) (np : ps.Nodup) :
    (tagged xs ps).Nodup := by
  induction xs with
  | nil =>
    induction ps with
    | nil => simp [tagged]
    | cons y ys ih =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp np
      apply List.nodup_cons.mpr
      exact ⟨fun hm => fresh ((right_mem ([] : List X) ys y).mp hm), ih tail⟩
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    exact ⟨fun hm => fresh ((left_mem xs ps x).mp hm), ih tail⟩

open Classical
noncomputable section

def marks (labels : List X) (m : Replay.Message X R) : List X :=
  labels.filter fun x => decide (m.marked x)

def positions (J : Nat) (m : Replay.Message X R) : List Nat :=
  (List.range J).filter fun i => decide (m.positions i)

def Inside (labels : List X) (m : Replay.Message X R) : Prop :=
  ∀ x, m.marked x → x ∈ labels

theorem length_split {H : Replay.Table R X} {light : R → Prop} {a J : Nat}
    {labels : List X} {m : Replay.Message X R}
    (nd : labels.Nodup) (inside : Inside labels m) (short : Short H light a J m) :
    (marks labels m).length + (positions J m).length = a := by
  obtain ⟨limit, ⟨items, unique, card, lab, pos⟩, _⟩ := short
  have agree : ∀ u, u ∈ tagged (marks labels m) (positions J m) ↔ u ∈ items := by
    intro u
    cases u with
    | inl x =>
      rw [left_mem, lab]
      simp only [marks, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun h => ⟨inside x h, h⟩⟩
    | inr i =>
      rw [right_mem, pos]
      simp only [positions, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨And.right, fun h => ⟨limit i h, h⟩⟩
  have nd' : (tagged (marks labels m) (positions J m)).Nodup :=
    tagged_nodup (nd.filter _) (List.nodup_range.filter _)
  rw [← tagged_length, ← card]
  exact Nat.le_antisymm (Static.subsetLength nd' (fun {u} hx => (agree u).mp hx))
    (Static.subsetLength unique (fun {u} hx => (agree u).mpr hx))

/-- We allow exactly the cardinalities covered by the two numeric
hypotheses of Counting.cancellation. -/
def allowed (N k C z : Nat) : Prop :=
  2 * z ≤ k ∧ (2 * N)^z ≤ C * k^z

def label_choices (labels : List X) (k C z : Nat) : List (List X) :=
  if allowed labels.length k C z then choose labels z else []

def payloads (labels : List X) (k J a C : Nat) : List (List X × List Nat) :=
  combine (label_choices labels k C) (choose (List.range J)) a

theorem payload_bound (labels : List X) (k J a C : Nat)
    (hk : 0 < k) (large : k ≤ labels.length) :
    (payloads labels k J a C).length ≤ C * bin (k + J) a := by
  rw [payloads, combine_length]
  have second : (fun z => (choose (List.range J) z).length) = bin J := by
    funext z
    rw [choose_length, List.length_range]
  rw [second]
  apply cancellation _ labels.length k J a C hk large
  intro z _ nz
  by_cases ok : allowed labels.length k C z
  · exact ⟨by simp [label_choices, ok, choose_length], ok⟩
  · simp [label_choices, ok] at nz

abbrev Header (X R : Type) := Replay.Target X × (R → Nat)

def header (m : Replay.Message X R) : Header X R := (m.survivors, m.counts)

def assemble (entry : Header X R × (List X × List Nat)) : Replay.Message X R :=
  { survivors := entry.1.1
    counts := entry.1.2
    marked := fun x => x ∈ entry.2.1
    positions := fun i => i ∈ entry.2.2 }

theorem assembled {labels : List X} {J : Nat} {m : Replay.Message X R}
    (inside : Inside labels m) (limit : ∀ i, m.positions i → i < J) :
    assemble (header m, (marks labels m, positions J m)) = m := by
  have lab : (fun x => x ∈ marks labels m) = m.marked := by
    funext x
    apply propext
    simp only [marks, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨inside x h, h⟩⟩
  have pos : (fun i => i ∈ positions J m) = m.positions := by
    funext i
    apply propext
    simp only [positions, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨limit i h, h⟩⟩
  change (⟨m.survivors, m.counts, fun x => x ∈ marks labels m,
    fun i => i ∈ positions J m⟩ : Replay.Message X R) = m
  rw [lab, pos]

/-- The permitted label-list size is precisely the number of marks.
The other list has size a minus that number. -/
theorem occurs {H : Replay.Table R X} {light : R → Prop} {k J a C : Nat}
    {labels : List X} {m : Replay.Message X R}
    (nd : labels.Nodup) (inside : Inside labels m) (short : Short H light a J m)
    (ok : allowed labels.length k C (marks labels m).length) :
    (marks labels m, positions J m) ∈ payloads labels k J a C := by
  have hit : marks labels m ∈ label_choices labels k C (marks labels m).length := by
    rw [label_choices, if_pos ok]
    exact choose_filtered _ _
  have pos : positions J m ∈ choose (List.range J) (positions J m).length :=
    choose_filtered _ _
  have joined := combined (f := label_choices labels k C) (g := choose (List.range J))
    hit pos
  rw [length_split nd inside short] at joined
  exact joined

/-- Actual distinct messages, not an assumed enumeration. A header is
the pair of final survivors and the transmitted counts. -/
theorem count_messages {H : Replay.Table R X} {light : R → Prop}
    (labels : List X) (headers : List (Header X R)) (k J a C : Nat)
    (messages : List (Replay.Message X R))
    (nd : labels.Nodup) (hk : 0 < k) (large : k ≤ labels.length)
    (distinct : messages.Nodup)
    (valid : ∀ m ∈ messages, header m ∈ headers ∧ Inside labels m ∧
      Short H light a J m ∧ allowed labels.length k C (marks labels m).length) :
    messages.length ≤ headers.length * (C * bin (k + J) a) := by
  let table := (pairs headers (payloads labels k J a C)).map assemble
  have subset : messages ⊆ table := by
    intro m hm
    obtain ⟨hdr, inside, short, ok⟩ := valid m hm
    exact List.mem_map.mpr ⟨_, paired hdr (occurs nd inside short ok), assembled inside short.1⟩
  apply Nat.le_trans (Static.subsetLength distinct subset)
  unfold table
  rw [List.length_map, pairs_length]
  exact Nat.mul_le_mul_left _ (payload_bound labels k J a C hk large)

private theorem count_injection {p : X → Prop} (f : {x // p x} → Y)
    (inj : ∀ x y, f x = f y → x = y)
    (xs : List X) (nd : xs.Nodup) (inside : ∀ x ∈ xs, p x)
    (ys : List Y) (cover : ∀ x, f x ∈ ys) :
    xs.length ≤ ys.length := by
  have images : ∃ zs : List Y, zs.Nodup ∧ zs.length = xs.length ∧
      ∀ z ∈ zs, ∃ x : {x // p x}, x.val ∈ xs ∧ f x = z := by
    induction xs with
    | nil => exact ⟨[], List.nodup_nil, rfl, by simp⟩
    | cons x xs ih =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
      obtain ⟨zs, nz, size, members⟩ := ih tail (fun y hy => inside y (by simp [hy]))
      let u : {y // p y} := ⟨x, inside x (by simp)⟩
      refine ⟨f u :: zs, List.nodup_cons.mpr ⟨?_, nz⟩, by simp [size], ?_⟩
      · intro mem
        obtain ⟨v, hv, eq⟩ := members _ mem
        rw [inj v u eq] at hv
        exact fresh hv
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hm
        · exact ⟨u, List.mem_cons.mpr (Or.inl rfl), rfl⟩
        obtain ⟨v, hv, eq⟩ := members _ hm
        exact ⟨v, List.mem_cons.mpr (Or.inr hv), eq⟩
  obtain ⟨zs, unique, size, mem⟩ := images
  rw [← size]
  apply Static.subsetLength unique
  intro z hz
  obtain ⟨u, _, rfl⟩ := mem z hz
  exact cover u

theorem mark_bound {H : Replay.Table R X} {light : R → Prop} {a J : Nat}
    {labels : List X} {m : Replay.Message X R}
    (nd : labels.Nodup) (short : Short H light a J m)
    (rows : List R)
    (cover : ∀ r, ¬ light r → ¬ Replay.word H m.survivors r → r ∈ rows) :
    (marks labels m).length ≤ rows.length := by
  obtain ⟨f, valid, inj⟩ := short.2.2
  apply count_injection f inj _ (nd.filter _)
  · intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  · intro z
    exact cover (f z) (valid z).1 (valid z).2

/-- Combine the path and replay theorem with actual message enumeration.
The header list and the heavy-row estimates are external inputs. No
cardinality or injectivity hypothesis is imposed on the payloads. -/
theorem encoding_inequality {State : Type} {H : Replay.Table R X}
    {C : Replay.Controller X R State} {s : State}
    {tree : Questions.Tree (Replay.Target X)}
    (labels : List X) (headers : List (Header X R)) (k t w D : Nat)
    (light : R → Prop) (xs : List (Replay.Target X)) (nd : xs.Nodup)
    (domain : labels.Nodup) (large : k ≤ labels.length)
    (targets : ∀ A ∈ xs, ∀ x, A x → x ∈ labels)
    (ht : 0 < t) (tk : t ≤ k) (tw : t ≤ w)
    (supply : bin labels.length t ≤ 2 * xs.length)
    (law : Questions.Posterior (Questions.reserves k t w) tree xs)
    (paths : Replay.Target X → Replay.Trace X)
    (survive : Replay.Target X → Replay.Target X)
    (discards : Replay.Target X → List X)
    (executed : ∀ A ∈ xs, Execution H C (Questions.reserves k t w) A tree s A
      (pool H A) (paths A) (survive A) (discards A))
    (finish : ∀ A ∈ xs, (Replay.deleted (paths A)).length = t / 2)
    (width : ∀ A ∈ xs, ∃ rows : List R, rows.length ≤ w ∧
      ∀ i, Replay.word H A i → i ∈ rows)
    (listed : ∀ A ∈ xs, header (Replay.encode H light (survive A) (paths A)) ∈ headers)
    (heavy : ∀ A ∈ xs, ∃ rows : List R,
      (∀ r, ¬ light r → ¬ Replay.word H (survive A) r → r ∈ rows) ∧
      ∀ z, z ≤ rows.length → z ≤ t / 2 → allowed labels.length k D z) :
    ∃ J : Nat, J * (t * t) ≤ 132 * k * (w * w) ∧
      bin labels.length t ≤ 4 * (headers.length * (D * bin (k + J) (t / 2))) := by
  obtain ⟨J, messages, budget, distinct, lots, valid⟩ :=
    many_short_messages _ k t w light xs nd ht tk tw supply law paths survive discards
      executed finish width
  refine ⟨J, budget, Nat.le_trans lots (Nat.mul_le_mul_left 4 ?_)⟩
  apply count_messages (H := H) (light := light) labels headers k J (t / 2) D
    messages domain (Nat.lt_of_lt_of_le ht tk) large distinct
  intro m hm
  obtain ⟨_, short, A, hA, rfl⟩ := valid m hm
  have inside : Inside labels (Replay.encode H light (survive A) (paths A)) := by
    intro x hx
    apply targets A hA
    apply ((executed A hA).sound.1.recover x).mpr
    exact Or.inr (Replay.marked_deleted hx)
  refine ⟨listed A hA, inside, short, ?_⟩
  obtain ⟨rows, cover, ok⟩ := heavy A hA
  have size := length_split domain inside short
  exact ok _ (mark_bound domain short rows cover) (by omega)

end

end EqualUnions.Upper
