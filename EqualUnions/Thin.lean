import EqualUnions.Lower

/-!
# Small positive multiplicities and deterministic schedules

A useful row hits at least one and at most d labels of the given set.
Only sets of size exactly k are required in both lower bounds.
-/

namespace EqualUnions.Thin

open EqualUnions.Repair
section

variable {X R : Type}

def Useful (row : X → Bool) (S : List X) (d : Nat) : Prop :=
  0 < (S.filter row).length ∧ (S.filter row).length ≤ d

def Local (H : Replay.Table R X) (k d : Nat) : Prop :=
  ∀ S : List X, S.Nodup → S.length = k → ∃ r, Useful (H r) S d

private theorem all_hit (blocks : List (List X)) (row : X → Bool)
    (meet : ∀ b ∈ blocks, ∃ x ∈ b, row x = true) :
    blocks.length ≤ (blocks.flatten.filter row).length := by
  induction blocks with
  | nil => simp
  | cons b blocks ih =>
    obtain ⟨x, mem, hit⟩ := meet b (by simp)
    have start : 0 < (b.filter row).length := List.length_pos_of_mem
      (List.mem_filter.mpr ⟨mem, hit⟩)
    have tail := ih (fun c hc => meet c (List.mem_cons_of_mem _ hc))
    rw [List.length_cons, List.flatten_cons, List.filter_append, List.length_append]
    omega

/-- A common union forces every nonempty row on the flattened list
to have at least as many hits as there are blocks. -/
theorem avoids {H : Replay.Table R X} {k d : Nat} (thin : Local H k d)
    (sizes : List Nat) (arity : sizes.length = d+1) (sum : sizes.sum = k) :
    Resolve.Avoids H sizes := by
  rintro ⟨blocks, lengths, distinct, W, common⟩
  have count : blocks.length = d+1 := by simpa [← lengths] using arity
  have amount : blocks.flatten.length = k := by rw [List.length_flatten, lengths, sum]
  obtain ⟨r, pos, small⟩ := thin _ distinct amount
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨mem, hit⟩ := List.mem_filter.mp hx
  obtain ⟨b, hb, bx⟩ := List.mem_flatten.mp mem
  have on := (common b hb r).mp ⟨x, bx, hit⟩
  have many := all_hit blocks (H r) (fun c hc => (common c hc r).mpr on)
  omega

/-- Only the minimum size matters. Add the entire remainder to the
first block and use the quotient on all d other blocks. -/
def parts (k d : Nat) : List Nat :=
  (k/(d+1) + k%(d+1)) :: List.replicate d (k/(d+1))

theorem parts_spec (k d : Nat) :
    (parts k d).length = d+1 ∧ (parts k d).sum = k ∧
      ∀ v ∈ parts k d, k/(d+1) ≤ v := by
  have copies (n u : Nat) : (List.replicate n u).sum = n*u := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]
  refine ⟨by simp [parts], ?_, ?_⟩
  · have eq := Nat.mod_add_div k (d+1)
    rw [Nat.succ_mul] at eq
    rw [parts, List.sum_cons, copies]
    omega
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | mem
    · omega
    · have eq := (List.mem_replicate.mp mem).2
      omega

theorem dense (H : Replay.Table R X) (labels : List X) (rows : List R) (k d : Nat)
    (domain : labels.Nodup) (allR : ∀ r, r ∈ rows)
    (pos : 0 < d) (fits : k ≤ labels.length) (thin : Local H k d) :
    min (k/(d+1)+1) ((labels.length-k)/d+1) ≤ rows.length := by
  obtain ⟨arity, sum, big⟩ := parts_spec k d
  have bound := Dense.dense H labels rows (parts k d) (k/(d+1)) domain allR
    (by omega) (by omega) big (avoids thin _ arity sum)
  simpa [arity, sum] using bound

theorem ratio (k d : Nat) (pos : 0 < d) (dk : d < k) :
    k ≤ k/(d+1) * (4*d) := by
  let u := k/(d+1)
  have enough : 0 < u := Nat.div_pos dk (by omega)
  have eq : k%(d+1) + (d+1)*u = k := Nat.mod_add_div _ _
  have rem := Nat.mod_lt k (show 0 < d+1 by omega)
  have atLeast : d+1 ≤ (d+1)*u := Nat.le_mul_of_pos_right _ enough
  calc
    k ≤ 2*((d+1)*u) := by omega
    _ = u * (2*(d+1)) := by ac_rfl
    _ ≤ u * (4*d) := Nat.mul_le_mul_left _ (by omega)

theorem sparse (H : Replay.Table R X) (labels : List X) (rows : List R) (k d : Nat)
    (domain : labels.Nodup) (allX : ∀ x, x ∈ labels) (allR : ∀ r, r ∈ rows)
    (pos : 0 < d) (dk : d < k) (large : 2*k ≤ labels.length) (thin : Local H k d) :
    labels.length^k ≤ 2^(8736 * rows.length * d) * k^k := by
  obtain ⟨arity, sum, big⟩ := parts_spec k d
  have bound := Lower.sparse H labels rows (parts k d) (k/(d+1)) domain allX allR
    (by omega) (Nat.div_pos dk (by omega)) big (by omega) (avoids thin _ arity sum)
  rw [sum] at bound
  let u := k/(d+1)
  have room : k ≤ u * (4*d) := ratio k d pos dk
  let e := u * (4*d) - k
  have add : k+e = u * (4*d) := Nat.add_sub_of_le room
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k^e from Nat.pow_pos (by omega))
  calc
    labels.length^k * k^e ≤ labels.length^k * labels.length^e :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (labels.length^u)^(4*d) := by rw [← Nat.pow_add, add, Nat.pow_mul]
    _ ≤ (2^(2184 * rows.length) * k^u)^(4*d) := Nat.pow_le_pow_left bound _
    _ = 2^(8736 * rows.length * d) * k^k * k^e := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
        Nat.mul_assoc _ (k^k) (k^e), ← Nat.pow_add, add,
        show (8736 : Nat) = 2184*4 by decide]
      ac_rfl

/-! ## Fixed schedules -/

/-- All current transmitters leave if and only if their number is
at most d. A slot with no transmitters leaves the active set unchanged. -/
def serve (d : Nat) (slot : X → Bool) (S : List X) : List X :=
  if (S.filter slot).length ≤ d then S.filter (fun x => !(slot x)) else S

def run (d : Nat) : List (X → Bool) → List X → List X
  | [], S => S
  | slot :: rest, S => run d rest (serve d slot S)

def Clears (slots : List (X → Bool)) (k d : Nat) : Prop :=
  ∀ S : List X, S.Nodup → S.length = k → run d slots S = []

theorem throughput (d : Nat) (slots : List (X → Bool)) (S : List X) :
    S.length ≤ slots.length * d + (run d slots S).length := by
  induction slots generalizing S with
  | nil => simp [run]
  | cons slot rest ih =>
    have after := ih (serve d slot S)
    have split := Questions.split_size S slot
    rw [List.length_cons, Nat.succ_mul, run]
    by_cases small : (S.filter slot).length ≤ d
    · rw [serve, if_pos small] at after ⊢
      omega
    · rw [serve, if_neg small] at after ⊢
      omega

theorem unchanged {d : Nat} {slot : X → Bool} {S : List X}
    (useless : ¬ Useful slot S d) : serve d slot S = S := by
  unfold serve
  split
  · rename_i fit
    have empty : S.filter slot = [] := List.length_eq_zero_iff.mp (by
      unfold Useful at useless
      omega)
    apply List.filter_eq_self.mpr
    intro x hx
    have no := List.filter_eq_nil_iff.mp empty x hx
    simp [no]
  · rfl

/-- The first successful slot encounters the original set of
transmitters. This uses the actual state update, including overloads. -/
theorem first_success (d : Nat) (slots : List (X → Bool)) (S : List X)
    (active : 0 < S.length) (done : run d slots S = []) :
    ∃ slot ∈ slots, Useful slot S d := by
  induction slots with
  | nil => simp [run] at done; simp [done] at active
  | cons slot rest ih =>
    by_cases successful : Useful slot S d
    · exact ⟨slot, List.mem_cons_self .., successful⟩
    · rw [run, unchanged successful] at done
      obtain ⟨row, mem, useful⟩ := ih done
      exact ⟨row, List.mem_cons_of_mem _ mem, useful⟩

def asTable (slots : List (X → Bool)) : Replay.Table (Fin slots.length) X :=
  fun i => slots.get i

theorem initial_table {slots : List (X → Bool)} {k d : Nat}
    (pos : 0 < k) (done : Clears slots k d) : Local (asTable slots) k d := by
  intro S nd size
  obtain ⟨slot, mem, useful⟩ := first_success d slots S (by omega) (done S nd size)
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
  refine ⟨⟨i, hi⟩, ?_⟩
  change Useful slots[i] S d
  rw [eq]
  exact useful

/-- A fixed schedule that clears every exact k-set has both the
throughput and logarithmic lower bounds, for every k ≤ n. -/
theorem schedule (labels : List X) (slots : List (X → Bool)) (k d : Nat)
    (domain : labels.Nodup) (allX : ∀ x, x ∈ labels)
    (pos : 0 < d) (dk : d < k) (fits : k ≤ labels.length) (done : Clears slots k d) :
    k ≤ slots.length * d ∧ labels.length^k ≤ 2^(8736 * slots.length * d) * k^k := by
  have speed : k ≤ slots.length * d := by
    have enough := throughput d slots (labels.take k)
    rw [done _ (domain.sublist (List.take_sublist _ _)) (List.length_take_of_le fits),
        List.length_take_of_le fits] at enough
    simpa using enough
  refine ⟨speed, ?_⟩
  by_cases large : 2*k ≤ labels.length
  · have all : ∀ i : Fin slots.length, i ∈ List.finRange slots.length := by
      intro i
      exact List.mem_iff_getElem.mpr ⟨i.val, by simp, by rw [List.getElem_finRange]; rfl⟩
    have bound := sparse (asTable slots) labels (List.finRange slots.length) k d
      domain allX all pos dk large (initial_table (by omega) done)
    rwa [List.length_finRange] at bound
  · calc
      labels.length^k ≤ (2*k)^k := Nat.pow_le_pow_left (by omega) _
      _ = 2^k * k^k := Nat.mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (by rw [Nat.mul_assoc]; omega))

end

end EqualUnions.Thin
