import EqualUnions.Questions
import EqualUnions.Discard
import EqualUnions.Replay

/-!
# From actual histories to many distinct short messages

One common controller chooses membership questions from the current
word and prior state. The tree also branches on free observations used
for the posterior calculation. An execution records both the answers
and the labels of the charged discards.

The theorem assumes legal executions ending after the required number
of positive answers. It derives the bound on charged queries from the
shrinking pools, selects the short paths by averaging on the original
population, and proves that encoding them gives distinct messages.
It does not assume the number of discards, the length of the paths, or
injectivity of the encoder.
-/

namespace EqualUnions.Bridge

open EqualUnions.Questions

variable {X R State : Type}

/-- The two representations of a binary table. -/
def support (H : Replay.Table R X) (x : X) (r : R) : Prop := H r x = true

/-- Initially a label is available if its column is contained in the
current union. After a question we also exclude all previously tested
labels by intersecting with the earlier pool. -/
def pool (H : Replay.Table R X) (T : Replay.Target X) : Replay.Target X :=
  fun x => ∀ r, H r x = true → Replay.word H T r

def remove (T : Replay.Target X) (x : X) : Replay.Target X :=
  fun y => T y ∧ y ≠ x

def nextPool (H : Replay.Table R X) (P T : Replay.Target X) (x : X) :
    Replay.Target X :=
  fun y => P y ∧ y ≠ x ∧ pool H (remove T x) y

/-- S is the initial input indexing the tree. The changing parameters
are the remaining tree, controller state, current target, current pool,
membership transcript, final survivors and list of charged labels.
Only the discard rule needs a maximal-word certificate. -/
inductive Execution (H : Replay.Table R X) (C : Replay.Controller X R State)
    (h : Nat) (S : Replay.Target X) :
    Tree (Replay.Target X) → State → Replay.Target X → Replay.Target X →
      Replay.Trace X → Replay.Target X → List X → Prop where
  | stop {s T P} (done : C.ask s (Replay.word H T) = none) :
      Execution H C h S .stop s T P [] T []
  | observe {s T P tr B ds} {bit : Replay.Target X → Bool} {yes no} (r : R)
      (observed : bit S = true ↔ Replay.word H T r)
      (rest : Execution H C h S (if bit S then yes else no) s T P tr B ds) :
      Execution H C h S (.node .observe bit yes no) s T P tr B ds
  | high {s T} {P : Replay.Target X} {tr B ds} {bit : Replay.Target X → Bool} {yes no x}
      (eligible : P x)
      (asked : C.ask s (Replay.word H T) = some x)
      (answer : bit S = true ↔ T x)
      (rest : Execution H C h S (if bit S then yes else no)
        (C.update s (Replay.word H T) x (bit S)) (remove T x) (nextPool H P T x) tr B ds) :
      Execution H C h S (.node .high bit yes no) s T P ((x, bit S) :: tr) B ds
  | discard {s T P tr B ds} {bit : Replay.Target X → Bool} {yes no x}
      (legal : Discard (support H) h P x)
      (asked : C.ask s (Replay.word H T) = some x)
      (answer : bit S = true ↔ T x)
      (rest : Execution H C h S (if bit S then yes else no)
        (C.update s (Replay.word H T) x (bit S)) (remove T x) (nextPool H P T x) tr B ds) :
      Execution H C h S (.node .discard bit yes no) s T P ((x, bit S) :: tr) B (x :: ds)

variable {H : Replay.Table R X} {C : Replay.Controller X R State} {h : Nat}
variable {S T P B : Replay.Target X} {tr : Replay.Trace X} {ds : List X}
variable {tree : Tree (Replay.Target X)} {s : State}

private theorem earlier_pool {A : X → R → Prop} {Q : X → Prop}
    (part : sub Q P) (valid : Trace A h Q ds) : Trace A h P ds := by
  cases valid with
  | nil => exact .nil _
  | step smaller disc shrink gone tail =>
    exact .step (fun y hy => part y (smaller y hy)) disc shrink gone tail

/-- A charged query is the very same label as the corresponding deletion
in the discard trace. High-posterior queries may shrink the intervening
pools without being charged as discards. -/
theorem Execution.sound (path : Execution H C h S tree s T P tr B ds) :
    Replay.Run H C s T tr B ∧ Trace (support H) h P ds ∧
    tally charge tree S = tr.length ∧
    tally positive tree S = (Replay.deleted tr).length ∧
    tally discarded tree S = ds.length := by
  induction path with
  | stop done => exact ⟨.stop done, .nil _, rfl, rfl, rfl⟩
  | @observe s T P tr B ds bit yes no _ _ _ ih =>
    obtain ⟨run, trace, cost, pos, drops⟩ := ih
    refine ⟨run, trace, ?_, ?_, ?_⟩
    all_goals
      cases hb : bit S <;>
        simp [tally, charge, positive, discarded, hb] at cost pos drops ⊢ <;> assumption
  | @high s T P tr B ds bit yes no x _ asked answer _ ih =>
    obtain ⟨run, trace, cost, pos, drops⟩ := ih
    refine ⟨.step asked answer run, earlier_pool (Q := nextPool H P T x)
      (fun _ hy => hy.1) trace, ?_, ?_, ?_⟩
    all_goals
      cases hb : bit S <;>
        simp [tally, charge, positive, discarded, Replay.deleted, hb]
          at cost pos drops ⊢ <;> omega
  | @discard s T P tr B ds bit yes no x legal asked answer _ ih =>
    obtain ⟨run, trace, cost, pos, drops⟩ := ih
    refine ⟨.step asked answer run,
      .step (Q := P) (S := nextPool H P T x)
        (fun _ hx => hx) legal (fun _ hy => hy.1) (fun hx => hx.2.1 rfl) trace,
      ?_, ?_, ?_⟩
    all_goals
      cases hb : bit S <;>
        simp [tally, charge, positive, discarded, Replay.deleted, hb]
          at cost pos drops ⊢ <;> omega

/-- The initial row bound counts the word of the target, not the
number of rows in the whole table. -/
theorem Execution.drop_budget (path : Execution H C h S tree s S (pool H S) tr B ds)
    (positiveH : 0 < h) (rows : List R)
    (all : ∀ i, Replay.word H S i → i ∈ rows) :
    tally discarded tree S ≤ (h - 1) * rows.length := by
  have complete : ∀ i, active (support H) (pool H S) i → i ∈ rows := by
    rintro i ⟨x, possible, hit⟩
    exact all i (possible i hit)
  cases h with
  | zero => omega
  | succ d =>
    obtain ⟨_, disc, _, _, cost⟩ := path.sound
    rw [cost]
    exact fullDiscardBound rows complete disc

/-- Only the two unordered sets, with their original tags, are counted.
Neither an order nor an assignment of marks to rows is encoded. -/
def Short (H : Replay.Table R X) (light : R → Prop) (a J : Nat)
    (m : Replay.Message X R) : Prop :=
  (∀ i, m.positions i → i < J) ∧
  (∃ items : List (X ⊕ Nat), items.Nodup ∧ items.length = a ∧
    (∀ x, Sum.inl x ∈ items ↔ m.marked x) ∧
    (∀ i, Sum.inr i ∈ items ↔ m.positions i)) ∧
  (∃ f : {x // m.marked x} → R,
    (∀ x, ¬ light (f x) ∧ ¬ Replay.word H m.survivors (f x)) ∧
    (∀ x y, f x = f y → x = y))

theorem short_of_run {a J : Nat} (light : R → Prop)
    (run : Replay.Run H C s S tr B)
    (hits : (Replay.deleted tr).length = a) (limit : tr.length ≤ J) :
    Short H light a J (Replay.encode H light B tr) := by
  obtain ⟨items, nd, size, labels, positions⟩ := Replay.payload_size light run
  obtain ⟨f, valid, inj⟩ := Replay.marks_inject_into_rows H light B tr
  exact ⟨fun _ hi => Replay.position_bound light limit hi,
    ⟨items, nd, size.trans hits, labels, positions⟩,
    ⟨f, fun x => ⟨(valid x).1, (valid x).2.1⟩, inj⟩⟩

private theorem recovered_nodup {α β : Type} (xs : List α) (nd : xs.Nodup)
    (f : α → β) (g : β → α) (correct : ∀ x ∈ xs, g (f x) = x) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    refine ⟨?_, ih tail (fun y hy => correct y (by simp [hy]))⟩
    intro mem
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp mem
    apply fresh
    have same : y = x := (correct y (by simp [hy])).symm.trans
      ((congrArg g eq).trans (correct x (by simp)))
    exact same ▸ hy

/-- The initial list consists of distinct admissible targets. On each
target the given histories must follow one common deterministic controller.
The finite-tree and termination hypotheses are separate from the bound on
the lengths of the histories. N is the ambient number of possible inputs. -/
theorem many_short_messages (N k t w : Nat) (light : R → Prop)
    (xs : List (Replay.Target X)) (nd : xs.Nodup)
    (ht : 0 < t) (tk : t ≤ k) (tw : t ≤ w) (supply : N ≤ 2 * xs.length)
    (law : Posterior (reserves k t w) tree xs)
    (paths : Replay.Target X → Replay.Trace X)
    (survive : Replay.Target X → Replay.Target X)
    (discards : Replay.Target X → List X)
    (executed : ∀ A ∈ xs, Execution H C (reserves k t w) A tree s A
      (pool H A) (paths A) (survive A) (discards A))
    (finish : ∀ A ∈ xs, (Replay.deleted (paths A)).length = t / 2)
    (width : ∀ A ∈ xs, ∃ rows : List R, rows.length ≤ w ∧
      ∀ i, Replay.word H A i → i ∈ rows) :
    ∃ (J : Nat) (messages : List (Replay.Message X R)),
      J * (t * t) ≤ 132 * k * (w * w) ∧ messages.Nodup ∧
      N ≤ 4 * messages.length ∧
      ∀ m ∈ messages, Replay.decode H light C m J s ∈ xs ∧ Short H light (t / 2) J m ∧
        ∃ A ∈ xs, m = Replay.encode H light (survive A) (paths A) := by
  have big : 0 < reserves k t w := by
    have hmin := (reserves_bounds k t w ht tk tw).1
    have nonzero := Nat.mul_pos (Nat.lt_of_lt_of_le ht tk) (Nat.lt_of_lt_of_le ht tw)
    apply Classical.byContradiction
    intro bad
    rw [show reserves k t w = 0 by omega, Nat.zero_mul] at hmin
    omega
  have hits : ∀ A ∈ xs, tally positive tree A = t / 2 := by
    intro A hA
    exact (executed A hA).sound.2.2.2.1.trans (finish A hA)
  have drops : ∀ A ∈ xs, tally discarded tree A ≤ (reserves k t w - 1) * w := by
    intro A hA
    obtain ⟨rows, size, all⟩ := width A hA
    exact Nat.le_trans ((executed A hA).drop_budget big rows all)
      (Nat.mul_le_mul_left _ size)
  obtain ⟨J, ys, bound, sublist, lots, short⟩ :=
    quarter_for_encoding N k t w tree xs ht tk tw supply law hits drops
  let encode := fun A => Replay.encode H light (survive A) (paths A)
  let decode := fun m => Replay.decode H light C m J s
  have limit : ∀ A ∈ ys, (paths A).length ≤ J := by
    intro A hA
    have cost := (executed A (sublist.subset hA)).sound.2.2.1
    rw [← cost]
    exact (short A hA).2
  have correct : ∀ A ∈ ys, decode (encode A) = A := by
    intro A hA
    exact Replay.decode_correct light J (executed A (sublist.subset hA)).sound.1
      (limit A hA)
  refine ⟨J, ys.map encode, bound,
    recovered_nodup ys (nd.sublist sublist) encode decode correct,
    by simpa using lots, ?_⟩
  intro m hm
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hm
  have mem := sublist.subset hA
  refine ⟨?_, short_of_run light (executed A mem).sound.1 (finish A mem) (limit A hA),
    ⟨A, mem, rfl⟩⟩
  change decode (encode A) ∈ xs
  rw [correct A hA]
  exact mem

end EqualUnions.Bridge
