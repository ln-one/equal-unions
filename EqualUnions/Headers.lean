import EqualUnions.Upper

/-!
# Enumerating survivors and light-row counts

An integer count c is coded by the binary expansion of c+1, preceded
by one zero for each bit after its leading one. Include a zero count on
every omitted row. This makes the allocation of the counts unambiguous
even when a field is absent. A list of rows may be in any fixed order.

A bound of 88q on the sum of the depths gives q + 2 · 88q = 177q
bits for the entire vector. Padding with zeros gives a fixed length.
-/

namespace EqualUnions.Headers

open EqualUnions.Upper EqualUnions.Bridge EqualUnions.Counting

variable {X R : Type}

/-! ## Prefix-free counts -/

/-- Number of bits after the leading one of c+1. -/
def depth : Nat → Nat
  | 0 => 0
  | n+1 => depth (n/2) + 1
termination_by c => c
decreasing_by omega

def digits : Nat → List Bool
  | 0 => [true]
  | n+1 => digits (n/2) ++ [decide (n%2 = 1)]
termination_by c => c
decreasing_by omega

def gamma (c : Nat) : List Bool := List.replicate (depth c) false ++ digits c

/-- An integer characterization of floor(log₂(c+1)). -/
theorem depth_bounds (c : Nat) :
    2 ^ depth c ≤ c + 1 ∧ c + 1 < 2 ^ (depth c + 1) := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    cases c with
    | zero => simp [depth]
    | succ n =>
      have prev := ih (n/2) (by omega)
      rw [depth, Nat.pow_succ 2 (depth (n/2) + 1)]
      omega

theorem digits_length (c : Nat) : (digits c).length = depth c + 1 := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    cases c with
    | zero => simp [digits, depth]
    | succ n =>
      rw [digits, List.length_append, ih (n/2) (by omega), depth]
      rfl

theorem leading (c : Nat) : ∃ tail, digits c = true :: tail := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    cases c with
    | zero => exact ⟨[], by rw [digits]⟩
    | succ n =>
      obtain ⟨tail, eq⟩ := ih (n/2) (by omega)
      exact ⟨tail ++ [decide (n%2 = 1)], by rw [digits, eq]; rfl⟩

theorem gamma_length (c : Nat) : (gamma c).length = 2 * depth c + 1 := by
  rw [gamma, List.length_append, List.length_replicate, digits_length]
  omega

private theorem split_append {a b l r : List Bool}
    (size : a.length = b.length) (eq : a ++ l = b ++ r) : a = b ∧ l = r := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, eq⟩
    | cons y ys => simp at size
  | cons x xs ih =>
    cases b with
    | nil => simp at size
    | cons y ys =>
      obtain ⟨same, more⟩ := List.cons.inj eq
      obtain ⟨a, b⟩ := ih (Nat.succ.inj size) more
      exact ⟨by rw [same, a], b⟩

private theorem prefix_length {n m : Nat} {l r : List Bool}
    (eq : List.replicate n false ++ true :: l =
          List.replicate m false ++ true :: r) : n = m := by
  induction n generalizing m with
  | zero => cases m <;> simp [List.replicate_succ] at eq ⊢
  | succ n ih =>
    cases m with
    | zero => simp [List.replicate_succ] at eq
    | succ m =>
      rw [List.replicate_succ, List.replicate_succ] at eq
      exact congrArg Nat.succ (ih (List.cons.inj eq).2)

theorem digits_injective {a b : Nat} (same : digits a = digits b) : a = b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    have shape := congrArg List.length same
    rw [digits_length, digits_length] at shape
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b => simp [depth] at shape
    | succ a =>
      cases b with
      | zero => simp [depth] at shape
      | succ b =>
        rw [depth, depth] at shape
        rw [digits, digits] at same
        obtain ⟨heads, tails⟩ := split_append (by rw [digits_length, digits_length]; omega) same
        have half := ih (a/2) (by omega) heads
        have last := (List.cons.inj tails).1
        by_cases h : a % 2 = 1
        · simp [h] at last
          omega
        · simp [h] at last
          omega

/-- A count can be read before any trailing bits, including the padding
that makes every header the same length. -/
theorem gamma_prefix {a b : Nat} {l r : List Bool}
    (same : gamma a ++ l = gamma b ++ r) : a = b ∧ l = r := by
  have size : depth a = depth b := by
    obtain ⟨xa, ea⟩ := leading a
    obtain ⟨xb, eb⟩ := leading b
    rw [gamma, gamma, ea, eb, List.append_assoc, List.append_assoc,
      List.cons_append, List.cons_append] at same
    exact prefix_length same
  obtain ⟨heads, tail⟩ := split_append (by rw [gamma_length, gamma_length, size]) same
  rw [gamma, gamma] at heads
  have bits := (split_append (by rw [List.length_replicate, List.length_replicate, size]) heads).2
  exact ⟨digits_injective bits, tail⟩

def encodeRows (rows : List R) (counts : R → Nat) : List Bool :=
  rows.flatMap fun i => gamma (counts i)

def depthSum (rows : List R) (counts : R → Nat) : Nat :=
  (rows.map fun i => depth (counts i)).sum

theorem encodeRows_length (rows : List R) (counts : R → Nat) :
    (encodeRows rows counts).length = rows.length + 2 * depthSum rows counts := by
  unfold encodeRows depthSum
  induction rows with
  | nil => simp
  | cons i rs ih =>
    rw [List.flatMap_cons, List.length_append, gamma_length, ih, List.length_cons,
      List.map_cons, List.sum_cons]
    omega

theorem counts_unique {rows : List R} {c d : R → Nat} {l r : List Bool}
    (eq : encodeRows rows c ++ l = encodeRows rows d ++ r) :
    ∀ i ∈ rows, c i = d i := by
  induction rows with
  | nil => simp
  | cons i rs ih =>
    change (gamma (c i) ++ encodeRows rs c) ++ l =
      (gamma (d i) ++ encodeRows rs d) ++ r at eq
    rw [List.append_assoc, List.append_assoc] at eq
    obtain ⟨first, more⟩ := gamma_prefix eq
    intro j hj
    rcases List.mem_cons.mp hj with rfl | mem
    · exact first
    · exact ih more j mem

/-! ## A bounded list of all possibilities -/

def bitstrings : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 =>
    (bitstrings n).map (List.cons false) ++ (bitstrings n).map (List.cons true)

theorem bitstrings_length (n : Nat) : (bitstrings n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bitstrings, List.length_append, List.length_map, List.length_map, ih, Nat.pow_succ]
    omega

theorem bitstrings_all (bits : List Bool) : bits ∈ bitstrings bits.length := by
  induction bits with
  | nil => simp [bitstrings]
  | cons b bs ih =>
    rw [List.length_cons, bitstrings]
    cases b with
    | false => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_, ih, rfl⟩))
    | true => exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, ih, rfl⟩))

open Classical
noncomputable section

def parse (rows : List R) (bits : List Bool) : R → Nat :=
  if h : ∃ c : R → Nat, ∃ extra, encodeRows rows c ++ extra = bits then
    Classical.choose h
  else fun _ => 0

theorem parse_correct (rows : List R) (all : ∀ i, i ∈ rows)
    (c : R → Nat) (tail : List Bool) :
    parse rows (encodeRows rows c ++ tail) = c := by
  have existsCode : ∃ d : R → Nat, ∃ extra,
    encodeRows rows d ++ extra = encodeRows rows c ++ tail :=
    ⟨c, tail, rfl⟩
  rw [parse, dif_pos existsCode]
  obtain ⟨_, eq⟩ := Classical.choose_spec existsCode
  funext i
  exact counts_unique eq i (all i)

theorem listed_counts (rows : List R) (all : ∀ i, i ∈ rows) (c : R → Nat)
    (price : depthSum rows c ≤ 88 * rows.length) :
    c ∈ (bitstrings (177 * rows.length)).map (parse rows) := by
  let padding := List.replicate (177 * rows.length - (encodeRows rows c).length) false
  have size : (encodeRows rows c ++ padding).length = 177 * rows.length := by
    unfold padding
    rw [List.length_append, List.length_replicate, encodeRows_length]
    omega
  have allbits := bitstrings_all (encodeRows rows c ++ padding)
  rw [size] at allbits
  exact List.mem_map.mpr ⟨_, allbits, parse_correct rows all c padding⟩

/-! ## The surviving labels -/

def selected (labels : List X) (S : Replay.Target X) : List X :=
  labels.filter fun x => decide (S x)

theorem selected_mem {labels : List X} {S : Replay.Target X} {x : X} :
    x ∈ selected labels S ↔ x ∈ labels ∧ S x := by
  simp [selected]

theorem disjoint {State : Type} {H : Replay.Table R X} {C : Replay.Controller X R State}
    {s : State} {S B : Replay.Target X} {tr : Replay.Trace X} (run : Replay.Run H C s S tr B) :
    ∀ x ∈ Replay.deleted tr, ¬ B x := by
  induction run with
  | stop => simp [Replay.deleted]
  | @step s S x b tail B _ _ rest ih =>
    cases b with
    | false => exact ih
    | true =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl | mem
      · intro hb
        exact ((rest.recover _).mpr (Or.inl hb)).2 rfl
      · exact ih y mem

theorem select_union (labels : List X) (S A B : Replay.Target X)
    (union : ∀ x, S x ↔ A x ∨ B x) (sep : ∀ x, B x → ¬ A x) :
    (selected labels S).length = (selected labels A).length + (selected labels B).length := by
  unfold selected
  induction labels with
  | nil => simp
  | cons x xs ih =>
    by_cases hb : B x
    · have hs := (union x).mpr (Or.inr hb)
      simp [List.filter, hb, hs, sep x hb, ih, Nat.add_assoc]
    · by_cases ha : A x
      · have hs := (union x).mpr (Or.inl ha)
        simp [List.filter, ha, hb, hs, ih, Nat.succ_add]
      · have hs : ¬ S x := by simp [union x, ha, hb]
        simp [List.filter, ha, hb, hs, ih]

theorem survivor_count {State : Type} {H : Replay.Table R X} {C : Replay.Controller X R State}
    {s : State} {S B : Replay.Target X} {tr : Replay.Trace X}
    {labels : List X} (nd : labels.Nodup) (within : ∀ x, S x → x ∈ labels)
    (run : Replay.Run H C s S tr B) :
    (selected labels S).length = (selected labels B).length + (Replay.deleted tr).length := by
  let removed := fun x => x ∈ Replay.deleted tr
  have eq := select_union labels S B removed run.recover (disjoint run)
  have L : (selected labels removed).Nodup := nd.filter _
  have same : (selected labels removed).length = (Replay.deleted tr).length := by
    apply Nat.le_antisymm
    · apply Static.subsetLength L
      intro x hx
      exact (selected_mem.mp hx).2
    · apply Static.subsetLength run.nodup
      intro x hx
      exact selected_mem.mpr ⟨within x ((run.recover x).mpr (Or.inr hx)), hx⟩
  exact eq.trans (congrArg (fun n => (selected labels B).length + n) same)

def headers (labels : List X) (rows : List R) (b : Nat) : List (Header X R) :=
  pairs ((choose labels b).map (fun bs x => x ∈ bs))
    ((bitstrings (177 * rows.length)).map (parse rows))

theorem headers_length (labels : List X) (rows : List R) (b : Nat) :
    (headers labels rows b).length = bin labels.length b * 2 ^ (177 * rows.length) := by
  rw [headers, pairs_length, List.length_map, List.length_map, choose_length,
    bitstrings_length]

theorem recorded {State : Type} {H : Replay.Table R X} {C : Replay.Controller X R State}
    {s : State} {S B : Replay.Target X} {tr : Replay.Trace X}
    {labels : List X} {t : Nat} (nd : labels.Nodup) (within : ∀ x, S x → x ∈ labels)
    (run : Replay.Run H C s S tr B) (size : (selected labels S).length = t)
    (hits : (Replay.deleted tr).length = t / 2) (light : R → Prop)
    (rows : List R) (all : ∀ i, i ∈ rows)
    (price : depthSum rows (Replay.encode H light B tr).counts ≤ 88 * rows.length) :
    header (Replay.encode H light B tr) ∈ headers labels rows (t - t/2) := by
  have count := survivor_count nd within run
  have len : (selected labels B).length = t - t/2 := by omega
  have entry : selected labels B ∈ choose labels (t - t/2) := by
    rw [← len]
    exact choose_filtered _ _
  have asSet : (fun x => x ∈ selected labels B) = B := by
    funext x
    apply propext
    simp only [selected, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hb => ⟨within x ((run.recover x).mpr (Or.inl hb)), hb⟩⟩
  exact paired (List.mem_map.mpr ⟨_, entry, asSet⟩) (listed_counts rows all _ price)

/-- Each surviving set has at most 177q bits of counts and 82q bits
of witness overhead. Two more bits pay for the two halves retained
by the population and search lemmas. -/
theorem count_for_growth {State : Type} {H : Replay.Table R X}
    {C : Replay.Controller X R State} {s : State}
    {tree : Questions.Tree (Replay.Target X)}
    (labels : List X) (rows : List R) (all : ∀ i, i ∈ rows)
    (k t : Nat) (light : R → Prop)
    (xs : List (Replay.Target X)) (nd : xs.Nodup)
    (domain : labels.Nodup) (large : k ≤ labels.length)
    (targets : ∀ A ∈ xs, ∀ x, A x → x ∈ labels)
    (size : ∀ A ∈ xs, (selected labels A).length = t)
    (ht : 0 < t) (tk : t ≤ k) (tq : t ≤ rows.length)
    (supply : bin labels.length t ≤ 2 * xs.length)
    (law : Questions.Posterior (Questions.reserves k t rows.length) tree xs)
    (paths : Replay.Target X → Replay.Trace X)
    (survive : Replay.Target X → Replay.Target X)
    (discards : Replay.Target X → List X)
    (executed : ∀ A ∈ xs, Execution H C (Questions.reserves k t rows.length) A tree s A
      (pool H A) (paths A) (survive A) (discards A))
    (finish : ∀ A ∈ xs, (Replay.deleted (paths A)).length = t / 2)
    (price : ∀ A ∈ xs,
      depthSum rows (Replay.encode H light (survive A) (paths A)).counts ≤ 88 * rows.length)
    (heavy : ∀ A ∈ xs, ∃ heavyRows : List R,
      (∀ r, ¬ light r → ¬ Replay.word H (survive A) r → r ∈ heavyRows) ∧
      ∀ z, z ≤ heavyRows.length → z ≤ t / 2 →
        allowed labels.length k (2 ^ (82 * rows.length)) z) :
    ∃ J : Nat, J * (t * t) ≤ 132 * k * (rows.length * rows.length) ∧
      bin labels.length t ≤ 2 ^ (261 * rows.length) *
        (bin labels.length (t - t/2) * bin (k + J) (t / 2)) := by
  have listed : ∀ A ∈ xs, header (Replay.encode H light (survive A) (paths A)) ∈
      headers labels rows (t - t/2) :=
    fun A hA => recorded domain (targets A hA) (executed A hA).sound.1
      (size A hA) (finish A hA) light rows all (price A hA)
  obtain ⟨J, budget, cost⟩ := encoding_inequality labels (headers labels rows (t - t/2))
    k t rows.length (2 ^ (82 * rows.length)) light xs nd domain large targets
    ht tk tq supply law paths survive discards executed finish
    (fun _ _ => ⟨rows, Nat.le_refl _, fun i _ => all i⟩) listed heavy
  rw [headers_length] at cost
  refine ⟨J, budget, Nat.le_trans cost ?_⟩
  have pay : 4 * 2 ^ (177 * rows.length) * 2 ^ (82 * rows.length) ≤
      2 ^ (261 * rows.length) := by
    rw [show 4 = 2 ^ 2 by decide, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ pay)
  exact Nat.le_of_eq (by ac_rfl)

end

end EqualUnions.Headers
