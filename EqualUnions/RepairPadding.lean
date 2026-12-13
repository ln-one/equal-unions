import EqualUnions.RepairCovers

/-!
# Padding covers to prescribed sizes

Put all occupied labels first in a permutation of the pool. Split the
remaining suffix among the covers, in order. Padding cannot activate
a new row because every added label belongs to the same pool.
-/

namespace EqualUnions.Repair

open Classical
noncomputable section

universe u v w
variable {α : Type u} {ρ : Type v} {ι : Type w}

/-- Padding only appends labels to each block, retaining the original order. -/
inductive Pads : List (List α) → List (List α) → Prop
  | nil : Pads [] []
  | cons (b extra : List α) {bs cs : List (List α)} :
      Pads bs cs → Pads (b :: bs) ((b ++ extra) :: cs)

private theorem move_to_front {x : α} {xs : List α} (hx : x ∈ xs) :
    ∃ ys, xs.Perm (x :: ys) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with he | hm
    · subst y
      exact ⟨ys, List.Perm.refl _⟩
    · obtain ⟨zs, hp⟩ := ih hm
      exact ⟨y :: zs, (List.Perm.cons y hp).trans (List.Perm.swap _ _ _)⟩

/-- Put the occupied labels first, freeing all others for padding. -/
theorem extract {used pool : List α} (hnd : used.Nodup)
    (hs : Inside pool used) : ∃ free, pool.Perm (used ++ free) := by
  induction used generalizing pool with
  | nil => exact ⟨pool, List.Perm.refl _⟩
  | cons x used ih =>
    obtain ⟨hne, htail⟩ := List.nodup_cons.mp hnd
    obtain ⟨rest, hp⟩ := move_to_front (hs x (by simp))
    have hinside : Inside rest used := by
      intro y hy
      have hm := hp.mem_iff.mp (hs y (List.mem_cons_of_mem _ hy))
      rcases List.mem_cons.mp hm with he | h
      · subst y
        exact False.elim (hne hy)
      · exact h
    obtain ⟨free, hp'⟩ := ih htail hinside
    exact ⟨free, hp.trans (List.Perm.cons x hp')⟩

/-- Any ordering of the pool permits the desired padding. This lemma only
rearranges lists and does not need the distinctness assumption. -/
private theorem place_extras (blocks : List (List α)) (sizes : List Nat) (spare : List α)
    (d : Nat) (arity : sizes.length = blocks.length)
    (small : ∀ b ∈ blocks, b.length ≤ d) (large : ∀ u ∈ sizes, d ≤ u)
    (budget : sizes.sum ≤ blocks.flatten.length + spare.length) :
    ∃ padded : List (List α), ∃ rest : List α,
      Pads blocks padded ∧ padded.map List.length = sizes ∧
      (blocks.flatten ++ spare).Perm (padded.flatten ++ rest) := by
  induction blocks generalizing sizes spare with
  | nil =>
    cases sizes with
    | nil => exact ⟨[], spare, Pads.nil, rfl, List.Perm.refl _⟩
    | cons => simp at arity
  | cons b bs ih =>
    cases sizes with
    | nil => simp at arity
    | cons u us =>
      have huw := large u (by simp)
      have hbw := small b (by simp)
      have htail : bs.flatten.length ≤ us.sum := by
        have bound : ∀ (ys : List (List α)) (vs : List Nat),
            vs.length = ys.length → (∀ y ∈ ys, y.length ≤ d) →
            (∀ v ∈ vs, d ≤ v) → ys.flatten.length ≤ vs.sum := by
          intro ys
          induction ys with
          | nil => intro vs _ _ _; simp
          | cons y ys inner =>
            intro vs hn hs hl
            cases vs with
            | nil => simp at hn
            | cons v vs =>
              have h := inner vs (by simpa using hn)
                (fun z hz => hs z (List.mem_cons_of_mem _ hz))
                (fun z hz => hl z (List.mem_cons_of_mem _ hz))
              have hy := hs y (by simp)
              have hv := hl v (by simp)
              simp only [List.flatten_cons, List.length_append, List.sum_cons]
              omega
        exact bound bs us (by simpa using arity)
          (fun y hy => small y (List.mem_cons_of_mem _ hy))
          (fun y hy => large y (List.mem_cons_of_mem _ hy))
      simp only [List.flatten_cons, List.length_append, List.sum_cons] at budget
      let extra := spare.take (u - b.length)
      let more := spare.drop (u - b.length)
      have enough : u - b.length ≤ spare.length := by omega
      have hextra : extra.length = u - b.length := by
        simp [extra, List.length_take, Nat.min_eq_left enough]
      have hmore : more.length = spare.length - (u - b.length) := by
        simp [more]
      have hsplit : spare = extra ++ more := (List.take_append_drop _ _).symm
      obtain ⟨cs, left, pads, hsizes, hp⟩ := ih us more
        (by simpa using arity)
        (fun y hy => small y (List.mem_cons_of_mem _ hy))
        (fun y hy => large y (List.mem_cons_of_mem _ hy))
        (by omega)
      have hswap : (bs.flatten ++ spare).Perm (extra ++ (bs.flatten ++ more)) := by
        rw [hsplit, ← List.append_assoc, ← List.append_assoc]
        exact List.Perm.append_right more List.perm_append_comm
      have hperm := hswap.trans (List.Perm.append_left extra hp)
      refine ⟨(b ++ extra) :: cs, left, Pads.cons _ _ pads, ?_, ?_⟩
      · have hnew : (b ++ extra).length = u := by rw [List.length_append]; omega
        simp [hnew, hsizes]
      · simp only [List.flatten_cons, List.append_assoc]
        exact List.Perm.append_left b hperm

private theorem pads_preserve_covers {hit : ρ → α → Prop} {rows : List ρ}
    {blocks padded : List (List α)} (hp : Pads blocks padded)
    (hc : ∀ b ∈ blocks, Covers hit rows b) :
    ∀ c ∈ padded, Covers hit rows c := by
  induction hp with
  | nil => simp
  | cons b extra h ih =>
    intro c hmem
    rcases List.mem_cons.mp hmem with he | ht
    · subst c
      intro r hr
      obtain ⟨x, hx, hrx⟩ := hc b (by simp) r hr
      exact ⟨x, List.mem_append.mpr (.inl hx), hrx⟩
    · exact ih (fun y hy => hc y (List.mem_cons_of_mem _ hy)) c ht

/-- Any m disjoint covers of size at most d can be padded to prescribed
sizes at least d with total at most the number of pool labels. -/
theorem pad (hit : ρ → α → Prop) (rows : List ρ) (pool : List α)
    (blocks : List (List α)) (sizes : List Nat) (d : Nat)
    (poolDistinct : pool.Nodup) (disjoint : blocks.flatten.Nodup)
    (valid : ∀ b ∈ blocks, Inside pool b ∧ Covers hit rows b ∧ b.length ≤ d)
    (arity : sizes.length = blocks.length)
    (large : ∀ u ∈ sizes, d ≤ u) (budget : sizes.sum ≤ pool.length) :
    ∃ padded : List (List α), Pads blocks padded ∧
      padded.map List.length = sizes ∧ padded.flatten.Nodup ∧
      Inside pool padded.flatten ∧ ∀ b ∈ padded, Covers hit rows b := by
  have hused : Inside pool blocks.flatten := by
    intro x hx
    obtain ⟨b, hb, hxb⟩ := List.mem_flatten.mp hx
    exact (valid b hb).1 x hxb
  obtain ⟨free, hperm⟩ := extract disjoint hused
  rw [hperm.length_eq, List.length_append] at budget
  obtain ⟨padded, rest, pads, hsizes, hp⟩ :=
    place_extras blocks sizes free d arity (fun b hb => (valid b hb).2.2) large budget
  have order := hperm.trans hp
  have nd : (padded.flatten ++ rest).Nodup := order.nodup_iff.mp poolDistinct
  refine ⟨padded, pads, hsizes, ?_, ?_, ?_⟩
  · exact (List.nodup_append.mp nd).1
  · intro x hx
    exact order.mem_iff.mpr (List.mem_append.mpr (.inl hx))
  · exact pads_preserve_covers pads (fun b hb => (valid b hb).2.1)

/-- Main outcome, combining repair and padding. The row list represents
exactly the rows active in the pool. Hence hitting every listed row gives
the whole common union. Every resulting block uses labels from the pool. -/
theorem repair_and_pad (hit : ρ → α → Prop) (rows : List ρ) (pool : List α)
    (ids : List ι) (draw reserve : ι → List α) (m t : Nat) (sizes : List Nat)
    (poolDistinct : pool.Nodup) (distinct : ids.Nodup) (count : ids.length = 2 * m)
    (draws : ∀ i ∈ ids, (draw i).Nodup ∧ Inside pool (draw i) ∧ (draw i).length ≤ t)
    (reserves : ∀ i ∈ ids, Inside pool (reserve i) ∧ Covers hit rows (reserve i))
    (sep : ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → ∀ x ∈ reserve i, x ∉ reserve j)
    (bound : (ids.map (loss hit rows ids draw reserve)).sum < m * t)
    (arity : sizes.length = m) (large : ∀ u ∈ sizes, 2 * t ≤ u)
    (budget : sizes.sum ≤ pool.length) :
    ∃ padded : List (List α), padded.map List.length = sizes ∧
      padded.flatten.Nodup ∧ Inside pool padded.flatten ∧
      ∀ b ∈ padded, Covers hit rows b := by
  obtain ⟨blocks, hlen, hnd, hvalid⟩ :=
    repair hit rows pool ids draw reserve m t distinct count draws reserves sep bound
  obtain ⟨padded, _, hp⟩ :=
    pad hit rows pool blocks sizes (2*t) poolDistinct hnd hvalid
      (arity.trans hlen.symm) large budget
  exact ⟨padded, hp⟩

/-- Equal unions on the listed active rows imply equal words on all rows
provided every row meeting the pool is listed. -/
theorem word_of_covers {hit : ρ → α → Prop} {rows : List ρ} {pool : List α}
    {blocks : List (List α)}
    (complete : ∀ r, Hit hit r pool → r ∈ rows)
    (inside : Inside pool blocks.flatten)
    (valid : ∀ b ∈ blocks, Covers hit rows b) :
    ∀ b ∈ blocks, ∀ r, Hit hit r b ↔ Hit hit r pool := by
  intro b hb r
  constructor
  · rintro ⟨x, hx, hrx⟩
    exact ⟨x, inside x (List.mem_flatten.mpr ⟨b, hb, hx⟩), hrx⟩
  · intro h
    exact valid b hb r (complete r h)

end
end EqualUnions.Repair
