import Std

/-!
# Replay of adaptive membership tests from a compressed message

The controller is an arbitrary deterministic state machine. Its state may
store the whole previous history, but the controller sees only the current
union and the actual answers. A valid run starts at a target set, removes a
queried label, and ends at the controller's stop signal.

The message consists of the final survivors, counts on light rows missed
by the survivors, the unordered set of last witnesses on the other missed
rows, and the positions of unmarked positive answers. Positions start at
zero. Neither the trace nor row-to-witness assignments are message fields.

The public theorem `message_injective` has no time or cardinality hypothesis.
For a known bound on the number of questions, `replay_correct` and
`decode_correct` give an explicit mathematical decoder. Predicates represent
sets, so membership tests on arbitrary predicates are noncomputable.
-/

namespace EqualUnions.Replay

universe u v w

variable {Label : Type u} {Row : Type v} {State : Type w}

abbrev Target (Label : Type u) := Label → Prop
abbrev Word (Row : Type v) := Row → Prop
abbrev Trace (Label : Type u) := List (Label × Bool)
abbrev Table (Row : Type v) (Label : Type u) := Row → Label → Bool

/-- A row belongs to the union precisely when it hits a member of the target. -/
def word (H : Table Row Label) (S : Target Label) : Word Row :=
  fun r => ∃ x, S x ∧ H r x = true

/-- A controller may retain all previous words, questions, and answers. -/
structure Controller (Label : Type u) (Row : Type v) (State : Type w) where
  ask : State → Word Row → Option Label
  update : State → Word Row → Label → Bool → State

/-- A negative test removes nothing from the target. Repeated questions are
allowed, with a negative answer after a label has already been removed. -/
inductive Run (H : Table Row Label) (C : Controller Label Row State) :
    State → Target Label → Trace Label → Target Label → Prop where
  | stop {s S} (done : C.ask s (word H S) = none) :
      Run H C s S [] S
  | step {s S x b tail B}
      (asked : C.ask s (word H S) = some x)
      (answered : b = true ↔ S x)
      (rest : Run H C (C.update s (word H S) x b) (fun y => S y ∧ y ≠ x) tail B) :
      Run H C s S ((x, b) :: tail) B

/-- The positive labels in deletion order. -/
def deleted : Trace Label → List Label
  | [] => []
  | (x, true) :: tail => x :: deleted tail
  | (_, false) :: tail => deleted tail

theorem deleted_append (p t : Trace Label) :
    deleted (p ++ t) = deleted p ++ deleted t := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    rcases e with ⟨x, b⟩
    cases b <;> simp [deleted, ih]

variable {H : Table Row Label} {C : Controller Label Row State}
variable {s : State} {S B : Target Label} {t : Trace Label}

/-- The run itself certifies the partition into survivors and deleted labels. -/
theorem Run.recover (run : Run H C s S t B) (y : Label) :
    S y ↔ B y ∨ y ∈ deleted t := by
  induction run with
  | stop => simp [deleted]
  | @step s S x b tail B _ answered _ ih =>
    cases b with
    | false =>
      have no : ¬ S x := by
        intro hx
        cases answered.mpr hx
      change S y ↔ B y ∨ y ∈ deleted tail
      rw [← ih]
      exact ⟨fun hy => ⟨hy, fun e => no (e ▸ hy)⟩, And.left⟩
    | true =>
      have yes : S x := answered.mp rfl
      simp only [deleted, List.mem_cons]
      constructor
      · intro hy
        by_cases eq : y = x
        · exact Or.inr (Or.inl eq)
        · rcases ih.mp ⟨hy, eq⟩ with hb | ht
          · exact Or.inl hb
          · exact Or.inr (Or.inr ht)
      · rintro (hb | eq | ht)
        · exact (ih.mpr (Or.inl hb)).1
        · exact eq.symm ▸ yes
        · exact (ih.mpr (Or.inr ht)).1

/-- Positive answers are distinct because a successful test removes its label. -/
theorem Run.nodup (run : Run H C s S t B) : (deleted t).Nodup := by
  induction run with
  | stop => simp [deleted]
  | @step s S x b tail B _ _ rest ih =>
    cases b with
    | false => exact ih
    | true =>
      apply List.nodup_cons.mpr
      refine ⟨?_, ih⟩
      intro hx
      exact ((rest.recover x).mpr (Or.inr hx)).2 rfl

/-- The number of hits of a row on a deletion list. -/
def tally (p : Label → Bool) : List Label → Nat
  | [] => 0
  | x :: xs => if p x then tally p xs + 1 else tally p xs

theorem tally_append (p : Label → Bool) (xs ys : List Label) :
    tally p (xs ++ ys) = tally p xs + tally p ys := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    cases hx : p x <;> simp [tally, hx, ih] <;> omega

theorem tally_pos_of_mem {p : Label → Bool} {xs : List Label} {x : Label}
    (member : x ∈ xs) (hit : p x = true) : 0 < tally p xs := by
  induction xs with
  | nil => cases member
  | cons y ys ih =>
    rcases List.mem_cons.mp member with eq | hy
    · subst y
      simp [tally, hit]
    · have smaller := ih hy
      cases h : p y <;> simp [tally, h, smaller]

/-- A witness is last if it was deleted and no later deletion hit this row. -/
def Last (p : Label → Bool) (xs : List Label) (x : Label) : Prop :=
  p x = true ∧ ∃ before after, xs = before ++ x :: after ∧ tally p after = 0

theorem Last.member {p : Label → Bool} {xs : List Label} {x : Label}
    (last : Last p xs x) : x ∈ xs := by
  rcases last with ⟨_, l, r, eq, _⟩
  rw [eq]
  exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))

theorem Last.prepend {p : Label → Bool} {xs : List Label} {x : Label}
    (last : Last p xs x) (ys : List Label) : Last p (ys ++ xs) x := by
  rcases last with ⟨hit, l, r, eq, zero⟩
  exact ⟨hit, ys ++ l, r, by rw [eq, List.append_assoc], zero⟩

theorem exists_last {p : Label → Bool} {xs : List Label} (pos : 0 < tally p xs) :
    ∃ x, Last p xs x := by
  induction xs with
  | nil => simp [tally] at pos
  | cons x xs ih =>
    by_cases h : 0 < tally p xs
    · obtain ⟨y, last⟩ := ih h
      exact ⟨y, last.prepend [x]⟩
    · have zero : tally p xs = 0 := by omega
      have hit : p x = true := by
        cases hp : p x <;> simp [tally, hp, zero] at pos ⊢
      exact ⟨x, hit, [], xs, rfl, zero⟩

theorem suffix_fresh {p t : Trace Label} {x : Label}
    (nd : (deleted (p ++ t)).Nodup) (mem : x ∈ deleted t) :
    x ∉ deleted p := by
  rw [deleted_append] at nd
  generalize deleted p = xs at nd ⊢
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have parts := List.nodup_cons.mp nd
    intro old
    rcases List.mem_cons.mp old with eq | inYs
    · subst y
      exact parts.1 (List.mem_append.mpr (Or.inr mem))
    · exact ih parts.2 inYs

/-- Unordered witness labels, without their witnessing rows or deletion times. -/
def marks (H : Table Row Label) (light : Row → Prop) (B : Target Label)
    (t : Trace Label) : Target Label :=
  fun x => ∃ r, ¬ light r ∧ ¬ word H B r ∧ Last (H r) (deleted t) x

theorem marked_deleted {light : Row → Prop} {x : Label}
    (marked : marks H light B t x) : x ∈ deleted t := by
  obtain ⟨_, _, _, last⟩ := marked
  exact last.member

/-- On a heavy row missed by the survivors the unordered marks suffice.
A mark for another row can never create a spurious hit. -/
theorem heavy_replay {p : Trace Label} {light : Row → Prop} {r : Row}
    (nd : (deleted (p ++ t)).Nodup)
    (heavy : ¬ light r) (miss : ¬ word H B r) :
    (∃ x, marks H light B (p ++ t) x ∧ x ∉ deleted p ∧ H r x = true)
        ↔ 0 < tally (H r) (deleted t) := by
  constructor
  · rintro ⟨x, mark, fresh, hit⟩
    have mem := marked_deleted mark
    rw [deleted_append] at mem
    exact tally_pos_of_mem ((List.mem_append.mp mem).resolve_left fresh) hit
  · intro pos
    obtain ⟨x, last⟩ := exists_last pos
    refine ⟨x, ⟨r, heavy, miss, ?_⟩, suffix_fresh nd last.member, last.1⟩
    rw [deleted_append]
    exact last.prepend _

structure Message (Label : Type u) (Row : Type v) where
  survivors : Target Label
  counts : Row → Nat
  marked : Target Label
  positions : Nat → Prop

/-- The message encodes no count on a heavy row or on a row hit by a survivor.
For a transmitted light count every initial hit is eventually deleted. -/
noncomputable def encode (H : Table Row Label) (light : Row → Prop)
    (B : Target Label) (t : Trace Label) : Message Label Row := by
  classical
  exact {
    survivors := B
    counts := fun r => if light r ∧ ¬ word H B r then tally (H r) (deleted t) else 0
    marked := marks H light B t
    positions := fun i => ∃ x, t[i]? = some (x, true) ∧ ¬ marks H light B t x
  }

/-- Reconstruct a word from the message and previously decoded tests. -/
def readWord (H : Table Row Label) (light : Row → Prop)
    (m : Message Label Row) (p : Trace Label) : Word Row :=
  fun r => word H m.survivors r ∨
    (light r ∧ tally (H r) (deleted p) < m.counts r) ∨
    (¬ light r ∧ ∃ x, m.marked x ∧ x ∉ deleted p ∧ H r x = true)

/-- The reconstructed word agrees with the actual word at every suffix. -/
theorem readWord_correct {p : Trace Label} (light : Row → Prop)
    (run : Run H C s S t B) (nd : (deleted (p ++ t)).Nodup) :
    readWord H light (encode H light B (p ++ t)) p = word H S := by
  funext r
  apply propext
  have current : word H S r ↔ word H B r ∨ 0 < tally (H r) (deleted t) := by
    constructor
    · rintro ⟨x, hx, hit⟩
      rcases (run.recover x).mp hx with hb | ht
      · exact Or.inl ⟨x, hb, hit⟩
      · exact Or.inr (tally_pos_of_mem ht hit)
    · rintro (⟨x, hb, hit⟩ | hp)
      · exact ⟨x, (run.recover x).mpr (Or.inl hb), hit⟩
      · obtain ⟨x, last⟩ := exists_last hp
        exact ⟨x, (run.recover x).mpr (Or.inr last.member), last.1⟩
  rw [current]
  by_cases hb : word H B r
  · simp [readWord, encode, hb]
  by_cases hl : light r
  · simp [readWord, encode, hb, hl, deleted_append, tally_append]
  · simpa [readWord, encode, hb, hl] using
      (heavy_replay (p := p) (t := t) nd hl hb)

/-- A mark suffices at the first visit. The freshness test handles any
subsequent visit to a label that has already been deleted. -/
noncomputable def readAnswer (m : Message Label Row) (p : Trace Label)
    (x : Label) : Bool := by
  classical
  exact decide ((m.marked x ∧ x ∉ deleted p) ∨ m.positions p.length)

theorem readAnswer_correct {p : Trace Label} {x : Label} {b : Bool}
    (light : Row → Prop) (run : Run H C s S ((x, b) :: t) B)
    (nd : (deleted (p ++ (x, b) :: t)).Nodup) :
    readAnswer (encode H light B (p ++ (x, b) :: t)) p x = b := by
  have faithful : b = true ↔ S x := by
    cases run with
    | step _ answered _ => exact answered
  have position :
      (encode H light B (p ++ (x, b) :: t)).positions p.length ↔
        b = true ∧ ¬ marks H light B (p ++ (x, b) :: t) x := by
    simp [encode, and_assoc]
  have correct :
      (((encode H light B (p ++ (x, b) :: t)).marked x ∧ x ∉ deleted p) ∨
        (encode H light B (p ++ (x, b) :: t)).positions p.length) ↔ b = true := by
    rw [position]
    constructor
    · rintro (⟨mark, fresh⟩ | ⟨yes, _⟩)
      · have mem := marked_deleted (show marks H light B (p ++ (x, b) :: t) x from mark)
        rw [deleted_append] at mem
        exact faithful.mpr ((run.recover x).mpr
          (Or.inr ((List.mem_append.mp mem).resolve_left fresh)))
      · exact yes
    · intro yes
      by_cases marked : marks H light B (p ++ (x, b) :: t) x
      · exact Or.inl ⟨marked, suffix_fresh nd (by simp [yes, deleted])⟩
      · exact Or.inr ⟨yes, marked⟩
  classical
  unfold readAnswer
  cases b with
  | true => exact decide_eq_true (correct.mpr rfl)
  | false => exact decide_eq_false (fun h => Bool.noConfusion (correct.mp h))

/-- Replay with a known upper bound on the number of tests. -/
noncomputable def replay (H : Table Row Label) (light : Row → Prop)
    (C : Controller Label Row State) (m : Message Label Row) :
    Nat → State → Trace Label → Trace Label
  | 0, _, _ => []
  | n + 1, s, p =>
    let w := readWord H light m p
    match C.ask s w with
    | none => []
    | some x =>
      let b := readAnswer m p x
      (x, b) :: replay H light C m n (C.update s w x b) (p ++ [(x, b)])

theorem replay_suffix {p : Trace Label} (light : Row → Prop)
    (n : Nat) (run : Run H C s S t B)
    (nd : (deleted (p ++ t)).Nodup) (bound : t.length ≤ n) :
    replay H light C (encode H light B (p ++ t)) n s p = t := by
  induction n generalizing s S t p with
  | zero =>
    have nil : t = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)
    subst t
    rfl
  | succ n ih =>
    have hw := readWord_correct light run nd
    cases run with
    | stop done =>
      simp only [replay, hw, done]
    | @step s S x b tail B asked answered rest =>
      have ha := readAnswer_correct light (Run.step asked answered rest) nd
      simp only [replay, hw, asked, ha]
      have shorter : tail.length ≤ n := Nat.le_of_succ_le_succ bound
      have shifted : (deleted ((p ++ [(x, b)]) ++ tail)).Nodup := by
        simpa only [List.append_assoc, List.singleton_append] using nd
      have hrec := ih (p := p ++ [(x, b)]) rest shifted shorter
      rw [List.append_assoc, List.singleton_append] at hrec
      exact congrArg (List.cons (x, b)) hrec

theorem replay_correct (light : Row → Prop) (n : Nat)
    (run : Run H C s S t B) (bound : t.length ≤ n) :
    replay H light C (encode H light B t) n s [] = t := by
  exact replay_suffix (p := []) light n run run.nodup bound

noncomputable def decode (H : Table Row Label) (light : Row → Prop)
    (C : Controller Label Row State) (m : Message Label Row)
    (n : Nat) (s : State) : Target Label :=
  fun x => m.survivors x ∨ x ∈ deleted (replay H light C m n s [])

theorem decode_correct (light : Row → Prop) (n : Nat)
    (run : Run H C s S t B) (bound : t.length ≤ n) :
    decode H light C (encode H light B t) n s = S := by
  unfold decode
  rw [replay_correct light n run bound]
  funext x
  exact propext (run.recover x).symm

/-- No time bound is needed for injectivity. The two runs share only their
table, light-row criterion, controller, and initial controller state. -/
theorem message_injective {S' B' : Target Label} {t' : Trace Label}
    (light : Row → Prop) (left : Run H C s S t B) (right : Run H C s S' t' B')
    (same : encode H light B t = encode H light B' t') :
    t = t' ∧ S = S' ∧ B = B' := by
  let n := t.length + t'.length
  have l : t.length ≤ n := by unfold n; omega
  have r : t'.length ≤ n := by unfold n; omega
  have traceEq := replay_correct light n left l
  have targetEq := decode_correct light n left l
  rw [same, replay_correct light n right r] at traceEq
  rw [same, decode_correct light n right r] at targetEq
  exact ⟨traceEq.symm, targetEq.symm, congrArg Message.survivors same⟩

/-!
## Exact accounting of marked and unmarked positives

The next list is a proof witness for the size of a set. Its order is
never part of the message. Each positive contributes either its label
or its position, using disjoint summands to distinguish the two kinds.
-/

private noncomputable def charged (Z : Target Label) : Trace Label → Nat → List (Label ⊕ Nat)
  | [], _ => []
  | (_, false) :: rest, k => charged Z rest (k + 1)
  | (x, true) :: rest, k =>
    (by
      classical
      exact if Z x then Sum.inl x else Sum.inr k) :: charged Z rest (k + 1)

private theorem charged_length (Z : Target Label) (t : Trace Label) (k : Nat) :
    (charged Z t k).length = (deleted t).length := by
  induction t generalizing k with
  | nil => rfl
  | cons e tail ih =>
    rcases e with ⟨x, b⟩
    cases b <;> simp [charged, deleted, ih]

private theorem charged_label (Z : Target Label) (t : Trace Label) (k : Nat) (y : Label) :
    Sum.inl y ∈ charged Z t k ↔ Z y ∧ y ∈ deleted t := by
  induction t generalizing k with
  | nil => simp [charged, deleted]
  | cons e tail ih =>
    rcases e with ⟨x, b⟩
    cases b with
    | false => exact ih (k + 1)
    | true =>
      by_cases hx : Z x <;> by_cases eq : y = x
      · subst y
        simp [charged, hx, deleted]
      · simp [charged, hx, deleted, ih, eq]
      · subst y
        simp [charged, hx, deleted, ih]
      · simp [charged, hx, deleted, ih, eq]

private theorem charged_lower (Z : Target Label) (t : Trace Label) (k i : Nat)
    (mem : Sum.inr i ∈ charged Z t k) : k ≤ i := by
  induction t generalizing k with
  | nil => simp [charged] at mem
  | cons e tail ih =>
    rcases e with ⟨x, b⟩
    cases b with
    | false =>
      have h := ih (k + 1) mem
      omega
    | true =>
      rcases List.mem_cons.mp mem with eq | later
      · by_cases hx : Z x <;> simp [hx] at eq
        omega
      · have h := ih (k + 1) later
        omega

private theorem charged_position (Z : Target Label) (t : Trace Label) (k j : Nat) :
    Sum.inr (k + j) ∈ charged Z t k ↔
      ∃ x, t[j]? = some (x, true) ∧ ¬ Z x := by
  induction t generalizing k j with
  | nil => simp [charged]
  | cons e tail ih =>
    rcases e with ⟨x, b⟩
    cases j with
    | zero =>
      have absent : Sum.inr k ∉ charged Z tail (k + 1) := by
        intro m
        have h := charged_lower Z tail (k + 1) k m
        omega
      cases b <;> by_cases hx : Z x <;> simp [charged, hx, absent]
    | succ j =>
      have shift : k + j.succ = k + 1 + j := by omega
      have diff : k + 1 + j ≠ k := by omega
      have step := ih (k + 1) j
      cases b <;> by_cases hx : Z x <;> simp [charged, hx, shift, diff, step]

private theorem charged_nodup (Z : Target Label) (t : Trace Label) (k : Nat)
    (nd : (deleted t).Nodup) : (charged Z t k).Nodup := by
  induction t generalizing k with
  | nil => simp [charged]
  | cons e tail ih =>
    rcases e with ⟨x, b⟩
    cases b with
    | false => exact ih (k + 1) nd
    | true =>
      have fresh := List.nodup_cons.mp nd
      apply List.nodup_cons.mpr
      refine ⟨?_, ih (k + 1) fresh.2⟩
      intro mem
      by_cases hx : Z x
      · rw [if_pos hx] at mem
        exact fresh.1 ((charged_label Z tail (k + 1) x).mp mem).2
      · rw [if_neg hx] at mem
        have h := charged_lower Z tail (k + 1) k mem
        omega

/-- The disjoint union of the two transmitted sets has exactly as many
elements as there are positive answers. Thus each mark saves one position. -/
theorem payload_size (light : Row → Prop) (run : Run H C s S t B) :
    ∃ items : List (Label ⊕ Nat), items.Nodup ∧ items.length = (deleted t).length ∧
      (∀ x, Sum.inl x ∈ items ↔ (encode H light B t).marked x) ∧
      (∀ i, Sum.inr i ∈ items ↔ (encode H light B t).positions i) := by
  let Z := marks H light B t
  refine ⟨charged Z t 0, charged_nodup Z t 0 run.nodup, charged_length Z t 0, ?_, ?_⟩
  · intro x
    rw [charged_label]
    exact ⟨And.left, fun m => ⟨m, marked_deleted m⟩⟩
  · intro i
    simpa only [Nat.zero_add] using charged_position Z t 0 i

/-! ## The remaining constraints on the message fields -/

private theorem tally_filter (p : Label → Bool) (xs : List Label) :
    (xs.filter p).length = tally p xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : p x <;> simp [tally, hx, ih]

/-- Each transmitted count really is the number of original target labels
hit by that row. No finiteness assumption on the ambient types is needed. -/
theorem initial_count (light : Row → Prop) (run : Run H C s S t B)
    {r : Row} (hl : light r) (miss : ¬ word H B r) :
    ∃ xs : List Label, xs.Nodup ∧
      (∀ x, x ∈ xs ↔ S x ∧ H r x = true) ∧
      xs.length = (encode H light B t).counts r := by
  refine ⟨(deleted t).filter (H r), run.nodup.filter _, ?_, ?_⟩
  · intro x
    rw [List.mem_filter, run.recover x]
    exact ⟨fun h => ⟨Or.inr h.1, h.2⟩, fun h =>
      ⟨h.1.resolve_left (fun hb => miss ⟨x, hb, h.2⟩), h.2⟩⟩
  · simp [encode, hl, miss, tally_filter]

private theorem last_cons {p : Label → Bool} {x y : Label} {xs : List Label}
    (last : Last p (x :: xs) y) : (y = x ∧ tally p xs = 0) ∨ Last p xs y := by
  rcases last with ⟨hit, before, after, eq, last⟩
  cases before with
  | nil =>
    have parts := List.cons.inj eq
    exact Or.inl ⟨parts.1.symm, by rw [parts.2]; exact last⟩
  | cons z zs =>
    exact Or.inr ⟨hit, zs, after, (List.cons.inj eq).2, last⟩

theorem Last.unique {p : Label → Bool} {x y : Label} {xs : List Label}
    (left : Last p xs x) (right : Last p xs y) : x = y := by
  induction xs with
  | nil => cases left.member
  | cons z zs ih =>
    rcases last_cons left with ⟨hx, zx⟩ | lx
    · rcases last_cons right with ⟨hy, _⟩ | ly
      · exact hx.trans hy.symm
      · have pos := tally_pos_of_mem ly.member ly.1
        omega
    · rcases last_cons right with ⟨_, zy⟩ | ly
      · have pos := tally_pos_of_mem lx.member lx.1
        omega
      · exact ih lx ly

/-- The marks inject into heavy rows missed by the survivors. The injection
is a cardinality certificate and is not transmitted to the decoder. -/
theorem marks_inject_into_rows (H : Table Row Label) (light : Row → Prop)
    (B : Target Label) (t : Trace Label) :
    ∃ f : { x // (encode H light B t).marked x } → Row,
      (∀ x, ¬ light (f x) ∧ ¬ word H B (f x) ∧
             Last (H (f x)) (deleted t) x.val) ∧
      (∀ x y, f x = f y → x = y) := by
  let Z := { x // (encode H light B t).marked x }
  have source (x : Z) : ∃ r, ¬ light r ∧ ¬ word H B r ∧
      Last (H r) (deleted t) x.val := x.property
  let f (x : Z) := Classical.choose (source x)
  have cert (x : Z) : ¬ light (f x) ∧ ¬ word H B (f x) ∧
      Last (H (f x)) (deleted t) x.val := Classical.choose_spec (source x)
  refine ⟨f, cert, ?_⟩
  intro x y eq
  have last := (cert x).2.2
  rw [eq] at last
  exact Subtype.ext (last.unique (cert y).2.2)

/-- The position field is supported on the publicly bounded interval. -/
theorem position_bound (light : Row → Prop) {n i : Nat} (limit : t.length ≤ n)
    (mem : (encode H light B t).positions i) : i < n := by
  obtain ⟨x, test, _⟩ := mem
  by_cases inside : i < t.length
  · omega
  · rw [List.getElem?_eq_none (by omega)] at test
    contradiction

end EqualUnions.Replay
