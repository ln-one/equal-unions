import Std

/-!
Equal unions. The support of a label is the predicate on rows given
by its column. All sets here are predicates, including sets of labels.
The first part reduces the dynamic bound to a static theorem. The
second part proves that theorem and removes the hypothesis.
-/

namespace EqualUnions
variable {X R : Type} {h : Nat}

def active (A : X → R → Prop) (P : X → Prop) (i : R) : Prop :=
  ∃ x, P x ∧ A x i

def sub {T : Type} (P Q : T → Prop) : Prop := ∀ x, P x → Q x

structure Packing (A : X → R → Prop) (h : Nat) (P : X → Prop)
    (W : R → Prop) (C : Fin h → X → Prop) : Prop where
  inside : ∀ j, sub (C j) P
  separate : ∀ j l x, C j x → C l x → j = l
  word : ∀ j i, active A (C j) i ↔ W i

def Achievable (A : X → R → Prop) (h : Nat) (P : X → Prop)
    (W : R → Prop) : Prop := ∃ C, Packing A h P W C

def IsMax (A : X → R → Prop) (h : Nat) (P : X → Prop)
    (W : R → Prop) : Prop :=
  Achievable A h P W ∧ ∀ V, Achievable A h P V → sub W V → sub V W

variable {A : X → R → Prop} {P Q : X → Prop} {W V : R → Prop}

theorem emptyWord (A : X → R → Prop) (h : Nat) (P : X → Prop) :
    Achievable A h P (fun _ => False) := by
  refine ⟨fun _ _ => False, ?_, ?_, ?_⟩
  · intro _ _ hfalse
    exact hfalse.elim
  · intro _ _ _ hfalse
    exact hfalse.elim
  · intro _ _
    simp [active]

theorem liftWord (hp : sub Q P) (hv : Achievable A h Q V) :
    Achievable A h P V := by
  obtain ⟨C, c⟩ := hv
  exact ⟨C, fun j x hx => hp x (c.inside j x hx), c.separate, c.word⟩

/-- Union closure is not automatic for disjoint families. Use only
those new labels that witness an actual enlargement. -/
theorem unionWord (hw : Achievable A h P W) (hv : Achievable A h P V) :
    Achievable A h P (fun i => W i ∨ V i) := by
  obtain ⟨C, c⟩ := hw
  obtain ⟨D, d⟩ := hv
  let fresh := fun x => ∃ i, A x i ∧ ¬ W i
  have dis : ∀ j x, C j x → fresh x → False := by
    rintro j x hx ⟨i, hi, hn⟩
    exact hn ((c.word j i).mp ⟨x, hx, hi⟩)
  refine ⟨fun j x => C j x ∨ (D j x ∧ fresh x), ?_, ?_, ?_⟩
  · rintro j x (hx | ⟨hx, _⟩)
    · exact c.inside j x hx
    · exact d.inside j x hx
  · rintro j l x (hx | ⟨hx, hfx⟩) (hy | ⟨hy, hfy⟩)
    · exact c.separate j l x hx hy
    · exact (dis j x hx hfy).elim
    · exact (dis l x hy hfx).elim
    · exact d.separate j l x hx hy
  · intro j i
    constructor
    · rintro ⟨x, hx | ⟨hx, _⟩, hi⟩
      · exact Or.inl ((c.word j i).mp ⟨x, hx, hi⟩)
      · exact Or.inr ((d.word j i).mp ⟨x, hx, hi⟩)
    · intro hit
      by_cases old : W i
      · obtain ⟨x, hx, hi⟩ := (c.word j i).mpr old
        exact ⟨x, Or.inl hx, hi⟩
      · obtain ⟨x, hx, hi⟩ := (d.word j i).mpr (hit.resolve_left old)
        exact ⟨x, Or.inr ⟨hx, i, hi, old⟩, hi⟩

/-- On any finite row set there is an achievable word containing
every achievable bit. -/
theorem largestOn (A : X → R → Prop) (h : Nat) (P : X → Prop) (rows : List R) :
    ∃ W, Achievable A h P W ∧ ∀ i ∈ rows, ∀ V, Achievable A h P V → V i → W i := by
  induction rows with
  | nil => exact ⟨_, emptyWord A h P, by simp⟩
  | cons i rows ih =>
    obtain ⟨W, hw, all⟩ := ih
    by_cases ex : ∃ V, Achievable A h P V ∧ V i
    · obtain ⟨V, hv, vi⟩ := ex
      refine ⟨_, unionWord hw hv, ?_⟩
      intro j hj U hu uj
      rcases List.mem_cons.mp hj with heq | hm
      · subst j
        exact Or.inr vi
      · exact Or.inl (all j hm U hu uj)
    · refine ⟨_, hw, ?_⟩
      intro j hj U hu uj
      rcases List.mem_cons.mp hj with heq | hm
      · subst j
        exact (ex ⟨U, hu, uj⟩).elim
      · exact all j hm U hu uj

theorem maximalExists (A : X → R → Prop) (h : Nat) (P : X → Prop)
    (rows : List R) (all : ∀ i, i ∈ rows) : ∃ W, IsMax A h P W := by
  obtain ⟨W, hw, covers⟩ := largestOn A h P rows
  exact ⟨W, hw, fun V hv _ i hi => covers i (all i) V hv hi⟩

theorem belowMax (hw : IsMax A h P W) (hv : Achievable A h P V) :
    sub V W := by
  intro i hi
  exact hw.2 _ (unionWord hw.1 hv) (fun _ h' => Or.inl h') i (Or.inr hi)

def Discard (A : X → R → Prop) (h : Nat) (P : X → Prop) (x : X) : Prop :=
  P x ∧ ∃ W, IsMax A h P W ∧ ∃ i, A x i ∧ ¬ W i

theorem nextStep (A : X → R → Prop) (h : Nat) (hh : 0 < h) (P : X → Prop)
    (rows : List R) (all : ∀ i, i ∈ rows) :
    Achievable A h P (active A P) ∨ ∃ x, Discard A h P x := by
  obtain ⟨W, hw⟩ := maximalExists A h P rows all
  by_cases eq : W = active A P
  · exact Or.inl (eq ▸ hw.1)
  · right
    apply Classical.byContradiction
    intro absent
    apply eq
    funext i
    apply propext
    constructor
    · intro wi
      obtain ⟨C, c⟩ := hw.1
      obtain ⟨x, hx, hit⟩ := (c.word ⟨0, hh⟩ i).mpr wi
      exact ⟨x, c.inside _ x hx, hit⟩
    · rintro ⟨x, px, hit⟩
      apply Classical.byContradiction
      intro neg
      exact absent ⟨x, px, W, hw, i, hit, neg⟩

/-- Other deletions may occur before the first discard and between
successive discards. Each later pool excludes the last discarded label. -/
inductive Trace (A : X → R → Prop) (h : Nat) : (X → Prop) → List X → Prop where
  | nil (P) : Trace A h P []
  | step {P Q S x xs} (p : sub Q P) (disc : Discard A h Q x)
      (shrink : sub S Q) (gone : ¬ S x) (tail : Trace A h S xs) :
      Trace A h P (x :: xs)

variable {xs : List X}

theorem insideTrace (tr : Trace A h P xs) :
    ∀ x ∈ xs, P x ∧ ∃ i, A x i := by
  induction tr with
  | nil => simp
  | @step P Q S x xs p disc shrink _ _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with heq | hmem
    · subst y
      obtain ⟨px, _, _, i, hit, _⟩ := disc
      exact ⟨p _ px, i, hit⟩
    · exact ⟨p _ (shrink _ (ih y hmem).1), (ih y hmem).2⟩

theorem distinctTrace (tr : Trace A h P xs) : xs.Nodup := by
  induction tr with
  | nil => exact List.nodup_nil
  | step _ _ _ gone tail ih =>
    exact List.nodup_cons.mpr ⟨fun hm => gone (insideTrace tail _ hm).1, ih⟩

/-- An arbitrary sequence of discards can never contain a nonempty
common word, regardless of how ties or the other deletions were chosen. -/
theorem noWordInTrace (hh : 0 < h) (tr : Trace A h P xs)
    (hv : Achievable A h (fun x => x ∈ xs) V) : ∀ i, ¬ V i := by
  induction tr with
  | nil =>
    intro i vi
    obtain ⟨C, c⟩ := hv
    obtain ⟨x, hx, _⟩ := (c.word ⟨0, hh⟩ i).mpr vi
    simpa using c.inside ⟨0, hh⟩ x hx
  | @step P Q S x xs p disc shrink gone tail ih =>
    obtain ⟨px, W, hw, r, hr, nr⟩ := disc
    have subpool : sub (fun y => y ∈ x :: xs) Q := by
      intro y hy
      rcases List.mem_cons.mp hy with heq | hm
      · exact heq.symm ▸ px
      · exact shrink _ (insideTrace tail y hm).1
    have nr' : ¬ V r := fun vr => nr (belowMax hw (liftWord subpool hv) r vr)
    obtain ⟨C, c⟩ := hv
    apply ih
    refine ⟨C, ?_, c.separate, c.word⟩
    intro j y hy
    rcases List.mem_cons.mp (c.inside j y hy) with heq | hm
    · subst y
      exact (nr' ((c.word j r).mp ⟨x, hy, hr⟩)).elim
    · exact hm

/-- The sole external combinatorial input in the discard bound.
For distinct labels with nonzero columns from the initial pool,
more than (h-1)w of them force a nonempty common word. -/
def StaticBound (A : X → R → Prop) (h : Nat) (P : X → Prop) (w : Nat) : Prop :=
  ∀ ys : List X, ys.Nodup → (∀ y ∈ ys, P y ∧ ∃ i, A y i) →
    (h-1)*w < ys.length →
      ∃ V, Achievable A h (fun x => x ∈ ys) V ∧ ∃ i, V i

theorem discardBound {w : Nat} (hh : 0 < h) (base : StaticBound A h P w)
    (tr : Trace A h P xs) : xs.length ≤ (h-1)*w := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨V, hv, i, hit⟩ :=
    base xs (distinctTrace tr) (insideTrace tr) (by omega)
  exact noWordInTrace hh tr hv i hit

end EqualUnions

/-!
A direct derivation of the finite static bound. For each active row
we attempt to reserve d = h - 1 separate labels, one for each slot
except the colour already present. An unused label starts the process.
-/
namespace EqualUnions
namespace Static
variable {X R T : Type} {d : Nat} {A : X → R → Prop}

/-- Greedily maximize a predicate on a finite list, keeping earlier
positive decisions. No decidability of the feasibility criterion is needed. -/
theorem maximize (ok : (T → Prop) → Prop) (xs : List T)
    {P : T → Prop} (hp : ok P) :
    ∃ Q, ok Q ∧ sub P Q ∧
         ∀ S, ok S → sub Q S → ∀ x ∈ xs, S x → Q x := by
  induction xs generalizing P with
  | nil => exact ⟨P, hp, fun _ h => h, by simp⟩
  | cons x xs ih =>
    by_cases possible : ∃ U, ok U ∧ sub P U ∧ U x
    · obtain ⟨U, hu, pu, ux⟩ := possible
      obtain ⟨Q, hq, uq, mx⟩ := ih hu
      refine ⟨Q, hq, fun i h => uq i (pu i h), ?_⟩
      intro S hs qs y hy sy
      rcases List.mem_cons.mp hy with e | hm
      · subst y
        exact uq x ux
      · exact mx S hs qs y hm sy
    · obtain ⟨Q, hq, pq, mx⟩ := ih hp
      refine ⟨Q, hq, pq, ?_⟩
      intro S hs qs y hy sy
      rcases List.mem_cons.mp hy with e | hm
      · subst y
        exact (possible ⟨S, hs, fun i h => qs i (pq i h), sy⟩).elim
      · exact mx S hs qs y hm sy

/-- A partial matching, on a set S of row slots. -/
structure Match (A : X → R → Prop) (P : X → Prop)
    (S : R × Fin d → Prop) (f : R × Fin d → X) : Prop where
  inside : ∀ s, S s → P (f s)
  hits : ∀ s, S s → A (f s) s.1
  unique : ∀ s t, S s → S t → f s = f t → s = t

variable {P : X → Prop} {S : R × Fin d → Prop} {f : R × Fin d → X}

/-- Each member of D can be freed by a matching on the very same
slots without changing any assignment whose original label is outside D. -/
def Mobile (A : X → R → Prop) (P : X → Prop)
    (S : R × Fin d → Prop) (f : R × Fin d → X) (D : X → Prop) : Prop :=
  ∀ x, D x → P x ∧ ∃ g, Match A P S g ∧
      (∀ s, S s → g s ≠ x) ∧ (∀ s, S s → ¬ D (f s) → g s = f s)

/-- Greatest region of mobile labels for the given matching. -/
def region (A : X → R → Prop) (P : X → Prop)
    (S : R × Fin d → Prop) (f : R × Fin d → X) (x : X) :=
  ∃ D, Mobile A P S f D ∧ D x

theorem mobile_region : Mobile A P S f (region A P S f) := by
  rintro x ⟨D, mob, dx⟩
  obtain ⟨px, g, mg, free, fix⟩ := mob x dx
  exact ⟨px, g, mg, free, fun s hs notin =>
    fix s hs (fun ds => notin ⟨D, mob, ds⟩)⟩

theorem initial_free (mf : Match A P S f) {x : X} (px : P x)
    (free : ∀ s, S s → f s ≠ x) : region A P S f x := by
  refine ⟨fun y => y = x, ?_, rfl⟩
  rintro y (e : y = x)
  subst y
  exact ⟨px, f, mf, free, fun _ _ _ => rfl⟩

private theorem rematch {g : R × Fin d → X} (mg : Match A P S g)
    {x : X} (px : P x) (free : ∀ s, S s → g s ≠ x)
    (s : R × Fin d) (hit : A x s.1) :
    ∃ u, Match A P (fun a => S a ∨ a = s) u ∧ u s = x ∧
        ∀ a, a ≠ s → u a = g a := by
  classical
  let u := fun a => if a = s then x else g a
  have us : u s = x := if_pos rfl
  have keep : ∀ a, a ≠ s → u a = g a := fun _ ne => if_neg ne
  have used : ∀ a, S a ∨ a = s → a ≠ s → S a :=
    fun _ amb ne => amb.resolve_right ne
  refine ⟨u, ⟨?_, ?_, ?_⟩, us, keep⟩
  · intro a ha
    by_cases e : a = s
    · subst a
      rwa [us]
    · rw [keep a e]
      exact mg.inside a (used a ha e)
  · intro a ha
    by_cases e : a = s
    · subst a
      rwa [us]
    · rw [keep a e]
      exact mg.hits a (used a ha e)
  · intro a b ha hb heq
    by_cases ea : a = s
    · subst a
      by_cases eb : b = s
      · exact eb.symm
      · rw [us, keep b eb] at heq
        exact (free b (used b hb eb) heq.symm).elim
    · by_cases eb : b = s
      · subst b
        rw [keep a ea, us] at heq
        exact (free a (used a ha ea) heq).elim
      · rw [keep a ea, keep b eb] at heq
        exact mg.unique a b (used a ha ea) (used b hb eb) heq

/-- Every slot adjacent to the mobile region is matched back into
that region. This is the alternating-path step, in predicate form. -/
theorem reaches (mf : Match A P S f) {s : R × Fin d}
    (maximal : ∀ u, Match A P (fun a => S a ∨ a = s) u → S s)
    (touch : active A (region A P S f) s.1) :
    S s ∧ region A P S f (f s) := by
  let D := region A P S f
  have mob : Mobile A P S f D := mobile_region
  obtain ⟨x, dx, hx⟩ := touch
  obtain ⟨px, g, mg, free, fix⟩ := mob x dx
  obtain ⟨u, mu, us, outside⟩ := rematch mg px free s hx
  have ss := maximal u mu
  refine ⟨ss, ?_⟩
  by_cases fs : D (f s)
  · exact fs
  have gs := fix s ss fs
  refine ⟨fun y => D y ∨ y = f s, ?_, Or.inr rfl⟩
  intro y hy
  rcases hy with dy | eq
  · obtain ⟨py, v, mv, fr, fx⟩ := mob y dy
    exact ⟨py, v, mv, fr, fun a ha na => fx a ha (fun h => na (Or.inl h))⟩
  · subst y
    refine ⟨mf.inside s ss, u, ⟨fun a ha => mu.inside a (Or.inl ha),
      fun a ha => mu.hits a (Or.inl ha),
      fun a b ha hb => mu.unique a b (Or.inl ha) (Or.inl hb)⟩, ?_, ?_⟩
    · intro a ha e
      by_cases as' : a = s
      · subst a
        rw [us] at e
        exact free s ss (gs.trans e.symm)
      · rw [outside a as'] at e
        exact as' (mg.unique a s ha ss (e.trans gs.symm))
    · intro a ha hn
      have ne : a ≠ s := fun e => hn (Or.inr (congrArg f e))
      exact (outside a ne).trans (fix a ha (fun h => hn (Or.inl h)))

def skipColour (c : Fin (d+1)) (j : Fin d) : Fin (d+1) :=
  ⟨if j.val < c.val then j.val else j.val+1, by split <;> omega⟩

theorem omit_hits {c l : Fin (d+1)} (ne : l ≠ c) :
    ∃ j : Fin d, skipColour c j = l := by
  by_cases hl : l.val < c.val
  · refine ⟨⟨l.val, by omega⟩, ?_⟩
    apply Fin.ext
    simp [skipColour, hl]
  · refine ⟨⟨l.val-1, by omega⟩, ?_⟩
    apply Fin.ext
    simp only [skipColour]
    split <;> omega

/-- Partial colouring. A row is processed once it has every colour.
No representative of an unprocessed row may already have a colour. -/
structure Paint (A : X → R → Prop) (P : X → Prop) (S : R × Fin d → Prop)
    (f : R × Fin d → X) (x : X) (U : R → Prop) (C : Fin (d+1) → X → Prop) :
    Prop where
  seed : C 0 x
  domain : ∀ j, sub (C j) (region A P S f)
  diff : ∀ j l y, C j y → C l y → j = l
  used : ∀ s, S s → ∀ j, C j (f s) → U s.1
  full : ∀ i, U i → ∀ j, active A (C j) i

variable {U : R → Prop} {C : Fin (d+1) → X → Prop} {x : X}

theorem paintMore (mf : Match A P S f) (paint : Paint A P S f x U C)
    {i : R} (unused : ¬ U i)
    (representatives : ∀ j, S (i,j) ∧ region A P S f (f (i,j)))
    {c : Fin (d+1)} (hit : active A (C c) i) :
    ∃ E, Paint A P S f x (fun r => U r ∨ r = i) E := by
  let E := fun l y => C l y ∨ ∃ j, skipColour c j = l ∧ y = f (i,j)
  have fresh : ∀ j l, ¬ C l (f (i,j)) := by
    intro j l old
    exact unused (paint.used (i,j) (representatives j).1 l old)
  refine ⟨E, ⟨Or.inl paint.seed, ?_, ?_, ?_, ?_⟩⟩
  · rintro j y (old | ⟨l, _, e⟩)
    · exact paint.domain j y old
    · subst y
      exact (representatives l).2
  · rintro j l y (old | ⟨u, ju, yu⟩) (old' | ⟨v, lv, yv⟩)
    · exact paint.diff j l y old old'
    · subst y
      exact (fresh v j old).elim
    · subst y
      exact (fresh u l old').elim
    · have uv : u = v := congrArg Prod.snd
        (mf.unique _ _ (representatives u).1 (representatives v).1 (yu.symm.trans yv))
      exact ju.symm.trans ((congrArg (skipColour c) uv).trans lv)
  · rintro s hs l (old | ⟨j, _, eq⟩)
    · exact Or.inl (paint.used s hs l old)
    · exact Or.inr (congrArg Prod.fst (mf.unique _ _ hs (representatives j).1 eq))
  · rintro r (processed | e) l
    · obtain ⟨y, cy, hy⟩ := paint.full r processed l
      exact ⟨y, Or.inl cy, hy⟩
    · subst r
      by_cases e : l = c
      · subst l
        obtain ⟨y, cy, hy⟩ := hit
        exact ⟨y, Or.inl cy, hy⟩
      · obtain ⟨j, hj⟩ := omit_hits e
        exact ⟨f (i,j), Or.inr ⟨j, hj, rfl⟩, mf.hits _ (representatives j).1⟩

theorem common_of_free (rows : List R) (all : ∀ i, active A P i → i ∈ rows)
    (mf : Match A P S f) (px : P x) (nonzero : ∃ i, A x i)
    (free : ∀ s, S s → f s ≠ x)
    (maximal : ∀ i ∈ rows, ∀ j u, Match A P (fun a => S a ∨ a = (i,j)) u → S (i,j)) :
    ∃ V, Achievable A (d+1) P V ∧ ∃ i, V i := by
  let ok := fun Q => ∃ E, Paint A P S f x Q E
  have start : ok (fun _ => False) := by
    refine ⟨fun j y => j = 0 ∧ y = x, ⟨⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩⟩
    · rintro j y ⟨_, e⟩
      subst y
      exact initial_free mf px free
    · rintro j l _ ⟨ej, _⟩ ⟨el, _⟩
      exact ej.trans el.symm
    · rintro s hs _ ⟨_, e⟩
      exact free s hs e
    · intro _ bad
      exact bad.elim
  obtain ⟨W, hw, _, best⟩ := maximize ok rows start
  obtain ⟨C, c⟩ := hw
  have inside : ∀ j, sub (C j) P := by
    intro j y cy
    exact (mobile_region y (c.domain j y cy)).1
  have exactHit : ∀ j i, active A (C j) i ↔ W i := by
    intro j i
    refine ⟨?_, fun wi => c.full i wi j⟩
    intro hit
    obtain ⟨y, cy, hy⟩ := hit
    have mem := all i ⟨y, inside j y cy, hy⟩
    by_cases wi : W i
    · exact wi
    · have rep : ∀ l, S (i,l) ∧ region A P S f (f (i,l)) := by
        intro l
        exact reaches mf (s := (i,l)) (maximal i mem l) ⟨y, c.domain j y cy, hy⟩
      have more : ok (fun r => W r ∨ r = i) :=
        paintMore mf c wi rep (c := j) ⟨y, cy, hy⟩
      exact best _ more (fun _ z => Or.inl z) i mem (Or.inr rfl)
  obtain ⟨i, hi⟩ := nonzero
  exact ⟨W, ⟨C, inside, c.diff, exactHit⟩, i, (exactHit 0 i).mp ⟨x, c.seed, hi⟩⟩

theorem subsetLength {α : Type} {xs ys : List α} (nd : xs.Nodup)
    (subList : xs ⊆ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨notin, tail⟩ := List.nodup_cons.mp nd
    have mem : x ∈ ys := subList (by simp)
    have subTail : xs ⊆ ys.erase x := by
      intro z hz
      have ne : z ≠ x := fun e => notin (e ▸ hz)
      exact (List.mem_erase_of_ne ne).mpr (subList (List.mem_cons.mpr (Or.inr hz)))
    have shorter := ih tail subTail
    rw [List.length_erase_of_mem mem] at shorter
    cases ys with
    | nil => simp at mem
    | cons y ys => simp_all only [List.length_cons]; omega

private theorem pigeonhole {α : Type} {xs ys : List α} (nd : xs.Nodup)
    (len : ys.length < xs.length) : ∃ x ∈ xs, x ∉ ys := by
  classical
  apply Classical.byContradiction
  intro h
  have subs : xs ⊆ ys := by
    intro x hx
    apply Classical.byContradiction
    intro hy
    exact h ⟨x, hx, hy⟩
  exact (Nat.not_le.mpr len) (subsetLength nd subs)

theorem staticBound (A : X → R → Prop) (d : Nat) (P : X → Prop)
    (rows : List R) (all : ∀ i, active A P i → i ∈ rows) :
    StaticBound A (d+1) P rows.length := by
  intro ys nd inside size
  let L := fun y => y ∈ ys
  let slots := rows.flatMap (fun i => (List.finRange d).map (fun j => (i,j)))
  have count : slots.length = d * rows.length := by
    unfold slots
    clear all size
    induction rows with
    | nil => simp
    | cons i rs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map,
        List.length_finRange, List.length_cons, Nat.mul_succ]
      omega
  have occurs : ∀ i ∈ rows, ∀ j : Fin d, (i,j) ∈ slots := by
    intro i hi j
    have insideJ : j ∈ List.finRange d := by
      refine List.mem_iff_getElem.mpr ⟨j.val, by simp, ?_⟩
      rw [List.getElem_finRange]
      rfl
    exact List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨j, insideJ, rfl⟩⟩
  obtain ⟨seed, _, _⟩ := pigeonhole (ys := ([] : List X)) nd (by simp; omega)
  let ok := fun Q => ∃ g : R × Fin d → X, Match A L Q g
  have empty : ok (fun _ => False) := by
    refine ⟨fun _ => seed, ⟨?_, ?_, ?_⟩⟩ <;> simp
  obtain ⟨S, ⟨f, mf⟩, _, mx⟩ := maximize ok slots empty
  obtain ⟨x, hx, notin⟩ := pigeonhole (ys := slots.map f) nd (by
    rw [List.length_map, count]
    simpa using size)
  refine common_of_free rows ?_ mf (x := x) hx (inside x hx).2 ?_ ?_
  · rintro i ⟨z, zmem, hit⟩
    exact all i ⟨z, (inside z zmem).1, hit⟩
  · intro s hs eq
    have smem := occurs s.1 (all s.1 ⟨f s, (inside _ (mf.inside s hs)).1, mf.hits s hs⟩) s.2
    exact notin (List.mem_map.mpr ⟨s, smem, eq⟩)
  · intro i hi j u mat
    exact mx _ ⟨u, mat⟩ (fun _ z => Or.inl z) _ (occurs i hi j) (Or.inr rfl)

end Static

/-- Dynamic discard theorem for any number of rows and labels. The row
list need only contain all rows hit at the beginning of the trace. -/
theorem fullDiscardBound {X R : Type} {A : X → R → Prop} {P : X → Prop}
    {d : Nat} {xs : List X} (rows : List R) (all : ∀ i, active A P i → i ∈ rows)
    (tr : Trace A (d+1) P xs) : xs.length ≤ d * rows.length := by
  simpa using discardBound (by omega) (Static.staticBound A d P rows all) tr

end EqualUnions
