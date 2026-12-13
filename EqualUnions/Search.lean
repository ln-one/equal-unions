import EqualUnions.Headers

/-!
# A finite deterministic querying rule

A public state keeps the list of targets consistent with the history,
the current version of each target, the set of untested candidates,
and the number of positive answers left to obtain. Reading the whole
current word refines the list, after which the rule chooses one question.
Its termination follows by induction on the size of the available pool.
-/

namespace EqualUnions.Search

open EqualUnions.Questions EqualUnions.Headers EqualUnions.Bridge
open Classical
noncomputable section

variable {X R : Type}

/-- A local statement at a nonempty posterior. The targets can have
multiplicity, all are covers of the pool word, and each has between t/2
and t labels. The uniform list is conditioned before asking the question. -/
def Progress (H : Replay.Table R X) (h : Nat) (labels : List X) (t : Nat) : Prop :=
  ∀ (P : Replay.Target X) (group : List (Replay.Target X))
    (current : Replay.Target X → Replay.Target X),
    0 < group.length →
    (∀ A ∈ group, sub (current A) P ∧
      Replay.word H (current A) = active (support H) P ∧
      t ≤ 2 * (selected labels (current A)).length ∧
      (selected labels (current A)).length ≤ t) →
    ∃ x, (P x ∧ group.length ≤ h * (group.filter (fun A => decide (current A x))).length)
      ∨ Discard (support H) h P x

/-- Every field is determined by the initial list, previously read
words and the answers to earlier questions. -/
structure Frame (X : Type) where
  inputs : List (Replay.Target X)
  current : Replay.Target X → Replay.Target X
  available : Replay.Target X
  goal : Nat

variable {H : Replay.Table R X} {h t : Nat}
variable {labels : List X} {s : Frame X} {w : Replay.Word R} {x : X}

def ready (H : Replay.Table R X) (s : Frame X) (w : Replay.Word R) : Replay.Target X :=
  fun x => s.available x ∧ ∀ r, H r x = true → w r

def agrees (H : Replay.Table R X) (s : Frame X) (w : Replay.Word R)
    (A : Replay.Target X) : Bool := decide (Replay.word H (s.current A) = w)

def group (H : Replay.Table R X) (s : Frame X) (w : Replay.Word R) :=
  s.inputs.filter (agrees H s w)

theorem group_mem {A : Replay.Target X} :
    A ∈ group H s w ↔ A ∈ s.inputs ∧ Replay.word H (s.current A) = w := by
  simp [group, agrees]

def reply (s : Frame X) (x : X) (A : Replay.Target X) : Bool := decide (s.current A x)

def branch (s : Frame X) (x : X) (b : Bool) : Replay.Target X → Bool :=
  if b then reply s x else fun A => !(reply s x A)

def advance (H : Replay.Table R X) (s : Frame X) (w : Replay.Word R) (x : X) (b : Bool) :
    Frame X where
  inputs := (group H s w).filter (branch s x b)
  current := fun A => remove (s.current A) x
  available := remove (ready H s w) x
  goal := s.goal - (if b then 1 else 0)

theorem advance_mem {A : Replay.Target X} {b : Bool} :
    A ∈ (advance H s w x b).inputs ↔ A ∈ group H s w ∧ reply s x A = b := by
  cases b <;> simp [advance, branch]

def legal (H : Replay.Table R X) (h : Nat) (s : Frame X) (w : Replay.Word R)
    (x : X) : Prop :=
  (ready H s w x ∧ (group H s w).length ≤ h * ((group H s w).filter (reply s x)).length)
  ∨ Discard (support H) h (ready H s w) x

def controller (H : Replay.Table R X) (h : Nat) : Replay.Controller X R (Frame X) where
  ask s w :=
    if s.goal = 0 then none
    else if valid : ∃ x, legal H h s w x then some (Classical.choose valid)
    else none
  update := advance H

/-- The invariant only applies to inputs still compatible with the
history. No bound is assumed on the number of queries. -/
def Valid (labels : List X) (t : Nat) (s : Frame X) : Prop :=
  s.goal ≤ t/2 ∧ ∀ A ∈ s.inputs,
    sub (s.current A) s.available ∧
    (selected labels (s.current A)).length = t - t/2 + s.goal

theorem ready_current (ok : Valid labels t s) {A : Replay.Target X}
    (inGroup : A ∈ group H s w) : sub (s.current A) (ready H s w) := by
  obtain ⟨mem, eq⟩ := group_mem.mp inGroup
  intro y hy
  refine ⟨(ok.2 A mem).1 y hy, ?_⟩
  intro i hit
  rw [← eq]
  exact ⟨y, hy, hit⟩

/-- At an observed word the public choice is legal whenever a positive
answer is still needed. On unrealizable histories the rule may stop. -/
theorem ask_legal (progress : Progress H h labels t) (ok : Valid labels t s)
    (more : s.goal ≠ 0) (nonempty : 0 < (group H s w).length) :
    ∃ x, (controller H h).ask s w = some x ∧ legal H h s w x := by
  have valid : ∃ x, legal H h s w x := by
    apply progress (ready H s w) (group H s w) s.current nonempty
    intro A mem
    have subA := ready_current ok mem
    have count := (ok.2 A (group_mem.mp mem).1).2
    have small := ok.1
    refine ⟨subA, ?_, by omega, by omega⟩
    funext r
    apply propext
    constructor
    · rintro ⟨y, hy, hit⟩
      exact ⟨y, subA y hy, hit⟩
    · rintro ⟨y, hy, hit⟩
      rw [(group_mem.mp mem).2]
      exact hy.2 r hit
  exact ⟨Classical.choose valid, by simp [controller, more, valid],
    Classical.choose_spec valid⟩

theorem swap_domain {V : List X} {A : Replay.Target X}
    (domain : labels.Nodup) (domain' : V.Nodup)
    (within : ∀ x, A x → x ∈ V) (allX : ∀ x, x ∈ labels) :
    (selected labels A).length = (selected V A).length := by
  apply Nat.le_antisymm
  · apply Static.subsetLength (domain.filter _)
    intro x hx
    have hit := (selected_mem.mp hx).2
    exact selected_mem.mpr ⟨within x hit, hit⟩
  · apply Static.subsetLength (domain'.filter _)
    intro x hx
    exact selected_mem.mpr ⟨allX x, (selected_mem.mp hx).2⟩

theorem remove_count (domain : labels.Nodup) (allX : ∀ y, y ∈ labels)
    (T : Replay.Target X) (x : X) :
    (selected labels T).length =
      (selected labels (remove T x)).length + (if T x then 1 else 0) := by
  by_cases yes : T x
  · let one : Replay.Target X := fun y => y = x
    have eq := select_union labels T (remove T x) one (by
      intro y
      by_cases same : y = x
      · subst y
        simp [one, yes]
      · simp [one, remove, same]) (by
        intro y eq h
        exact h.2 eq)
    have count : (selected labels one).length = 1 := by
      have nz : x ∈ selected labels one := selected_mem.mpr ⟨allX x, rfl⟩
      have pos := List.length_pos_of_mem nz
      have le : (selected labels one).length ≤ [x].length := by
        apply Static.subsetLength (domain.filter _)
        intro y hy
        exact List.mem_singleton.mpr (selected_mem.mp hy).2
      simp at le
      omega
    rw [eq, count, if_pos yes]
  · have eq : remove T x = T := by
      funext y
      apply propext
      exact ⟨And.left, fun hy => ⟨hy, fun e => yes (e ▸ hy)⟩⟩
    rw [eq, if_neg yes, Nat.add_zero]

theorem valid_next (domain : labels.Nodup) (allX : ∀ x, x ∈ labels)
    (ok : Valid labels t s) (more : s.goal ≠ 0)
    (H : Replay.Table R X) (w : Replay.Word R) (x : X) (b : Bool) :
    Valid labels t (advance H s w x b) := by
  refine ⟨Nat.le_trans (Nat.sub_le _ _) ok.1, ?_⟩
  intro A ha
  obtain ⟨mem, ans⟩ := advance_mem.mp ha
  have subA := ready_current ok mem
  have count := (ok.2 A (group_mem.mp mem).1).2
  refine ⟨fun y hy => ⟨subA y hy.1, hy.2⟩, ?_⟩
  have drop := remove_count domain allX (s.current A) x
  simp only [advance]
  cases b with
  | true =>
    have yes : s.current A x := of_decide_eq_true ans
    rw [if_pos yes] at drop
    simp only [if_true]
    omega
  | false =>
    have no : ¬ s.current A x := of_decide_eq_false ans
    rw [if_neg no] at drop
    simp only [Bool.false_eq_true, if_false]
    omega

theorem pool_decreases (domain : labels.Nodup) (allX : ∀ x, x ∈ labels)
    (hit : ready H s w x) (b : Bool) :
    (selected labels (advance H s w x b).available).length <
      (selected labels s.available).length := by
  have shorter := remove_count domain allX (ready H s w) x
  rw [if_pos hit] at shorter
  have bound : (selected labels (ready H s w)).length ≤
      (selected labels s.available).length := by
    apply Static.subsetLength (domain.filter _)
    intro y hy
    obtain ⟨mem, ok⟩ := selected_mem.mp hy
    exact selected_mem.mpr ⟨mem, ok.1⟩
  simp only [advance]
  omega

def live (H : Replay.Table R X) (s : Frame X) (A : Replay.Target X) : Replay.Target X :=
  ready H s (Replay.word H (s.current A))

/-- A single tree works for the whole current list. -/
def Can (H : Replay.Table R X) (h : Nat) (s : Frame X)
    (ys : List (Replay.Target X)) : Prop :=
  ∃ tree : Tree (Replay.Target X), Posterior h tree ys ∧
    ∀ A ∈ ys, ∃ tr B ds,
      Execution H (controller H h) h A tree s (s.current A) (live H s A) tr B ds ∧
      (Replay.deleted tr).length = s.goal

private theorem can_empty (H : Replay.Table R X) (h : Nat) (s : Frame X) :
    Can H h s [] :=
  ⟨.stop, trivial, by simp⟩

private theorem keep_matches {Y : Type} (xs : List Y) (f g : Y → Bool)
    (implies : ∀ y, g y = true → f y = true) :
    (xs.filter f).filter g = xs.filter g := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    cases hy : g y with
    | true => simp [hy, implies y hy, ih]
    | false => cases e : f y <;> simp [e, hy, ih]

/-- Separate realized words by reading one row at a time. Each leaf
has the exact list obtained by filtering for its whole word. -/
theorem observe {ys : List (Replay.Target X)} (rows : List R)
    (separate : ∀ A ∈ ys, ∀ B ∈ ys, (∀ r ∈ rows,
      Replay.word H (s.current A) r ↔ Replay.word H (s.current B) r) →
      Replay.word H (s.current A) = Replay.word H (s.current B))
    (each : ∀ w, 0 < (ys.filter (agrees H s w)).length →
      Can H h s (ys.filter (agrees H s w))) : Can H h s ys := by
  induction rows generalizing ys with
  | nil =>
    cases ys with
    | nil => exact can_empty _ _ _
    | cons A ys =>
      let w := Replay.word H (s.current A)
      have eq : (A :: ys).filter (agrees H s w) = A :: ys := by
        apply List.filter_eq_self.mpr
        intro B hb
        exact decide_eq_true (separate B hb A (List.mem_cons_self ..) (by simp))
      rw [← eq]
      exact each w (by rw [eq]; simp)
  | cons r rows ih =>
    let bit := fun A => decide (Replay.word H (s.current A) r)
    have next (f : Replay.Target X → Bool)
        (uniform : ∀ A B, Replay.word H (s.current A) = Replay.word H (s.current B) →
          f A = f B)
        (agreed : ∀ A B, f A = true → f B = true →
          (Replay.word H (s.current A) r ↔ Replay.word H (s.current B) r)) :
        Can H h s (ys.filter f) := by
      apply ih
      · intro A ha B hb same
        obtain ⟨a, fa⟩ := List.mem_filter.mp ha
        obtain ⟨b, fb⟩ := List.mem_filter.mp hb
        apply separate A a B b
        intro i hi
        rcases List.mem_cons.mp hi with rfl | mem
        · exact agreed A B fa fb
        · exact same i mem
      · intro w pos
        obtain ⟨A, ha⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
        obtain ⟨inBranch, eq⟩ := List.mem_filter.mp ha
        have aw : Replay.word H (s.current A) = w := of_decide_eq_true eq
        have keep : ∀ B, agrees H s w B = true → f B = true := by
          intro B matchWord
          have bw : Replay.word H (s.current B) = w := of_decide_eq_true matchWord
          rw [uniform B A (bw.trans aw.symm)]
          exact (List.mem_filter.mp inBranch).2
        rw [keep_matches ys f _ keep] at pos ⊢
        exact each w pos
    obtain ⟨ty, py, iy⟩ := next bit
      (by intro A B eq; simp [bit, eq]) (by
        intro A B ha hb
        simp [bit] at ha hb
        simp [ha, hb])
    obtain ⟨tn, pn, ineg⟩ := next (fun A => !(bit A))
      (by intro A B eq; simp [bit, eq]) (by
        intro A B ha hb
        simp [bit] at ha hb
        simp [ha, hb])
    refine ⟨.node .observe bit ty tn, ⟨(by intro bad; cases bad), py, pn⟩, ?_⟩
    intro A ha
    have observed : bit A = true ↔ Replay.word H (s.current A) r := by simp [bit]
    cases e : bit A with
    | true =>
      obtain ⟨tr, B, ds, path, finish⟩ := iy A (List.mem_filter.mpr ⟨ha, e⟩)
      exact ⟨tr, B, ds, .observe r observed (by simpa [e] using path), finish⟩
    | false =>
      obtain ⟨tr, B, ds, path, finish⟩ := ineg A (List.mem_filter.mpr ⟨ha, by simp [e]⟩)
      exact ⟨tr, B, ds, .observe r observed (by simpa [e] using path), finish⟩

private theorem advance_live (A : Replay.Target X) (x : X) (b : Bool)
    (mem : A ∈ group H s w) :
    live H (advance H s w x b) A =
      nextPool H (live H s A) (s.current A) x := by
  funext y
  apply propext
  have eq : live H s A = ready H s w := by rw [live, (group_mem.mp mem).2]
  rw [eq]
  change ((ready H s w y ∧ y ≠ x) ∧ pool H (remove (s.current A) x) y) ↔
    (ready H s w y ∧ y ≠ x ∧ pool H (remove (s.current A) x) y)
  exact and_assoc

/-- Attach the two continuation trees to the public question. The
answer is evaluated on each current target, and the same pool update
is used by both the tree and the replay trace. -/
theorem query (more : s.goal ≠ 0)
    (ask : (controller H h).ask s w = some x) (chosen : legal H h s w x)
    (steps : ∀ b, Can H h (advance H s w x b) (advance H s w x b).inputs) :
    Can H h s (group H s w) := by
  obtain ⟨yes, py, iy⟩ := steps true
  obtain ⟨no, pn, ineg⟩ := steps false
  have cont : ∀ b, ∀ A ∈ (advance H s w x b).inputs, ∃ tr B ds,
      Execution H (controller H h) h A (if b then yes else no)
        (advance H s w x b) (remove (s.current A) x) (live H (advance H s w x b) A)
        tr B ds ∧ (Replay.deleted tr).length = (advance H s w x b).goal := by
    intro b
    cases b
    · exact ineg
    · exact iy
  have next : ∀ A ∈ group H s w, ∃ tr B ds,
      Execution H (controller H h) h A (if reply s x A then yes else no)
        ((controller H h).update s (Replay.word H (s.current A)) x (reply s x A))
        (remove (s.current A) x) (nextPool H (live H s A) (s.current A) x) tr B ds ∧
      (Replay.deleted ((x, reply s x A) :: tr)).length = s.goal := by
    intro A mem
    obtain ⟨tr, B, ds, path, num⟩ := cont (reply s x A) A (advance_mem.mpr ⟨mem, rfl⟩)
    rw [advance_live A x _ mem] at path
    refine ⟨tr, B, ds, ?_, ?_⟩
    · rw [(group_mem.mp mem).2]
      exact path
    · cases hb : reply s x A <;> simp [advance, Replay.deleted, hb] at num ⊢ <;> omega
  rcases chosen with ⟨eligible, frequent⟩ | discard
  · refine ⟨.node .high (reply s x) yes no, ⟨fun _ => frequent, py, pn⟩, ?_⟩
    intro A mem
    obtain ⟨tr, B, ds, path, num⟩ := next A mem
    refine ⟨(x, reply s x A) :: tr, B, ds, .high ?_ ?_ ?_ path, num⟩
    · rw [live, (group_mem.mp mem).2]
      exact eligible
    · rw [(group_mem.mp mem).2]
      exact ask
    · simp [reply]
  · refine ⟨.node .discard (reply s x) yes no, ⟨(by intro bad; cases bad), py, pn⟩, ?_⟩
    intro A mem
    obtain ⟨tr, B, ds, path, num⟩ := next A mem
    refine ⟨(x, reply s x A) :: tr, B, x :: ds, .discard ?_ ?_ ?_ path, num⟩
    · rw [live, (group_mem.mp mem).2]
      exact discard
    · rw [(group_mem.mp mem).2]
      exact ask
    · simp [reply]

/-- The structural induction uses the size of the untested pool,
independently of any quantitative running-time bound. -/
theorem solve (rows : List R) (domain : labels.Nodup) (allX : ∀ x, x ∈ labels)
    (allR : ∀ i, i ∈ rows) (progress : Progress H h labels t)
    (ok : Valid labels t s) : Can H h s s.inputs := by
  suffices go : ∀ n, ∀ state : Frame X, Valid labels t state →
      (selected labels state.available).length = n → Can H h state state.inputs from
    go _ s ok rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro state inv num
    by_cases done : state.goal = 0
    · refine ⟨.stop, trivial, ?_⟩
      intro A _
      exact ⟨[], state.current A, [], .stop (by simp [controller, done]), done.symm⟩
    apply observe rows
    · intro A _ B _ same
      funext i
      exact propext (same i (allR i))
    · intro w pos
      obtain ⟨x, ask, allowed⟩ := ask_legal (w := w) progress inv done pos
      have hit : ready H state w x := allowed.elim And.left And.left
      apply query done ask allowed
      intro b
      have less := pool_decreases domain allX hit b
      rw [num] at less
      exact ih _ less _ (valid_next domain allX inv done H w x b) rfl

def start (xs : List (Replay.Target X)) (t : Nat) : Frame X :=
  ⟨xs, id, fun _ => True, t/2⟩

/-- Build one deterministic controller and a finite decision tree for
the entire prior. No input is discarded when the posterior is computed. -/
theorem search (H : Replay.Table R X) (h : Nat) (labels : List X) (rows : List R)
    (t : Nat) (xs : List (Replay.Target X))
    (domain : labels.Nodup) (allX : ∀ x, x ∈ labels) (allR : ∀ i, i ∈ rows)
    (size : ∀ A ∈ xs, (selected labels A).length = t)
    (progress : Progress H h labels t) :
    ∃ (C : Replay.Controller X R (Frame X)) (s : Frame X)
      (tree : Tree (Replay.Target X))
      (paths : Replay.Target X → Replay.Trace X)
      (survive : Replay.Target X → Replay.Target X)
      (discards : Replay.Target X → List X),
      Posterior h tree xs ∧
      (∀ A ∈ xs, Execution H C h A tree s A
        (pool H A) (paths A) (survive A) (discards A)) ∧
      (∀ A ∈ xs, (Replay.deleted (paths A)).length = t/2) := by
  have initial : Valid labels t (start xs t) := by
    refine ⟨Nat.le_refl _, ?_⟩
    intro A mem
    have count := size A mem
    exact ⟨fun _ _ => trivial, by change (selected labels A).length = t - t/2 + t/2; omega⟩
  obtain ⟨tree, law, ready⟩ := solve rows domain allX allR progress initial
  have whole (A : Replay.Target X) : live H (start xs t) A = pool H A := by
    funext x
    apply propext
    exact ⟨And.right, fun hx => ⟨trivial, hx⟩⟩
  let C := controller H h
  let s := start xs t
  have choosePath (A : Replay.Target X) :
      ∃ data : Replay.Trace X × Replay.Target X × List X, A ∈ xs →
        Execution H C h A tree s A (pool H A) data.1 data.2.1 data.2.2 ∧
        (Replay.deleted data.1).length = t/2 := by
    by_cases mem : A ∈ xs
    · obtain ⟨tr, B, ds, path, count⟩ := ready A mem
      rw [whole] at path
      exact ⟨(tr, B, ds), fun _ => ⟨path, count⟩⟩
    · exact ⟨([], A, []), fun bad => (mem bad).elim⟩
  let data := fun A => Classical.choose (choosePath A)
  exact ⟨C, s, tree, fun A => (data A).1, fun A => (data A).2.1, fun A => (data A).2.2,
    law, fun A mem => (Classical.choose_spec (choosePath A) mem).1,
    fun A mem => (Classical.choose_spec (choosePath A) mem).2⟩

end

end EqualUnions.Search
