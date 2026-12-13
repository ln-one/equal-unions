import EqualUnions.Eligible
import EqualUnions.Resolve
import EqualUnions.Growth

/-!
# The prescribed-sizes lower bound

Choose the population, restrict to good targets and run the search on
that family. The survivor bound holds for every possible outcome, so
the history used to choose the survivors costs no extra bits.

The bound in the sparse regime is n^u ≤ 2^(2184 q) k^u. For n ≥ 2k
this is within an absolute factor of u log₂(en/k). The exact dense
inequality is proved separately and holds on the entire range.
-/
namespace EqualUnions.Lower
open EqualUnions.Population EqualUnions.Moments EqualUnions.Eligible
open EqualUnions.Counting EqualUnions.Upper EqualUnions.Tail
open EqualUnions.Headers EqualUnions.Bridge EqualUnions.Questions

variable {X R : Type}
variable (H : Replay.Table R X) (labels : List X) (rows : List R)
open Classical
noncomputable section

def family (M t : Nat) (V : List X) :=
  ((choose V t).filter (fun ys =>
    !(bad (heavy H rows M t V) (t-t/2) ys) && !(costly H rows M t V ys))).map carrier

theorem good_supply (M t : Nat) (V : List X) (nd : V.Nodup)
    (ht : 2 ≤ t) (large : 2*t ≤ V.length) (qpos : 0 < rows.length)
    (reg : Regular H rows M t V) :
    (family H rows M t V).Nodup ∧ bin V.length t ≤ 2*(family H rows M t V).length := by
  have tails := quarter V t (heavy H rows M t V) (cheap H rows t) (budget H rows t) nd ht
    large (Population.start H rows t) (rare H rows M t V reg large)
    (mono H rows M t V) (paid H rows t)
  have fees := few_costly H rows M t V (by omega) (by omega) qpos
  unfold family
  constructor
  · apply carrier_nodup nd ((choose_nodup nd t).filter _)
    intro ys hy
    exact (mem_choose.mp (List.mem_filter.mp hy).1).1
  · have cnt := restrict_two (choose V t) (bad (heavy H rows M t V) (t-t/2))
      (costly H rows M t V)
    rw [choose_length] at cnt
    rw [List.length_map]
    omega

theorem good_target {M t : Nat} {V : List X} {A : Replay.Target X}
    (ha : A ∈ family H rows M t V) :
    ∃ Y : List X, Y.Sublist V ∧ Y.length = t ∧ A = carrier Y ∧
      bad (heavy H rows M t V) (t-t/2) Y = false ∧ costly H rows M t V Y = false := by
  obtain ⟨Y, hy, eq⟩ := List.mem_map.mp ha
  obtain ⟨inside, good⟩ := List.mem_filter.mp hy
  obtain ⟨sub, sz⟩ := mem_choose.mp inside
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at good
  exact ⟨Y, sub, sz, eq.symm, good⟩

/-- The search is on the entire label space. Only the random target
population has been restricted to V. -/
theorem encoding (sizes : List Nat) (t : Nat)
    (domain : labels.Nodup) (allX : ∀ x, x ∈ labels) (allR : ∀ r, r ∈ rows)
    (arity : 0 < sizes.length) (big : ∀ v ∈ sizes, 2*t ≤ v)
    (ht : 2 ≤ t) (tk : 2*t ≤ sizes.sum) (tq : t ≤ rows.length)
    (kn : sizes.sum ≤ labels.length) (avoid : Resolve.Avoids H sizes) :
    ∃ N J : Nat, 2*t ≤ N ∧ labels.length^7 * sizes.sum ≤ N^8 ∧
      J*(t*t) ≤ 132*sizes.sum*(rows.length*rows.length) ∧
      bin N t ≤ 2^(261*rows.length) * (bin N (t-t/2) * bin (sizes.sum+J) (t/2)) := by
  let M := level labels.length sizes.sum
  let h := reserves sizes.sum t rows.length
  obtain ⟨V, sub, bigV, density, reg⟩ := find_population H rows t labels sizes.sum
    (by omega) (by omega) kn
  have nd := domain.sublist sub
  have fit : 2*t ≤ V.length := by omega
  obtain ⟨unique, supply⟩ := good_supply H rows M t V nd ht fit (by omega) reg
  let xs := family H rows M t V
  have within : ∀ A ∈ xs, ∀ x, A x → x ∈ V := by
    intro A ha
    obtain ⟨Y, subY, _, rfl, _⟩ := good_target H rows ha
    exact fun _ hx => subY.subset hx
  have card : ∀ A ∈ xs, (selected V A).length = t := by
    intro A ha
    obtain ⟨Y, subY, sz, rfl, _⟩ := good_target H rows ha
    exact (select_support V nd Y subY).trans sz
  have fullCard : ∀ A ∈ xs, (selected labels A).length = t := by
    intro A ha
    exact (Search.swap_domain domain nd (within A ha) allX).trans (card A ha)
  have next := Resolve.progress H labels rows sizes sizes.length t rows.length allX
    domain allR arity (by omega) (by omega) tq
    (fun _ _ => ⟨rows, Nat.le_refl _, fun r _ => allR r⟩) rfl big avoid
  obtain ⟨C, s, tree, paths, survive, discards, law, executed, finish⟩ :=
    Search.search H h labels rows t xs domain allX allR fullCard next
  have safe : ∀ A ∈ xs, ¬heavy H rows M t V (survive A) := by
    intro A ha
    obtain ⟨Y, subY, sz, rfl, ok, _⟩ := good_target H rows ha
    exact survivor_good H rows M t V Y nd subY sz (executed _ ha).sound.1 (finish _ ha) ok
  have price : ∀ A ∈ xs, depthSum rows
      (Replay.encode H (light H M t V) (survive A) (paths A)).counts ≤ 88*rows.length := by
    intro A ha
    obtain ⟨Y, subY, _, rfl, _, fees⟩ := good_target H rows ha
    exact light_bill H rows M t V Y (nd.sublist subY) (executed _ ha).sound.1 (safe _ ha) fees
  obtain ⟨J, budgetJ, inequality⟩ := count_for_growth (H:=H) (C:=C) (s:=s) V rows allR
      sizes.sum t (light H M t V) xs unique nd bigV within card (by omega) (by omega) tq
      supply law paths survive discards executed finish price (by
        intro A ha
        obtain ⟨rs, cover, bound⟩ := witness_budget H rows M t V labels.length sizes.sum
          sub.length_le (by omega) kn (by omega) rfl (safe A ha)
        exact ⟨rs, fun r => cover r (allR r), bound⟩)
  exact ⟨V.length, J, fit, density, budgetJ, inequality⟩

theorem sum_floor (sizes : List Nat) (u : Nat) (big : ∀ v ∈ sizes, u ≤ v) :
    sizes.length*u ≤ sizes.sum := by
  induction sizes with
  | nil => simp
  | cons v vs ih =>
    have low := big v (by simp)
    have rest := ih fun w hw => big w (by simp [hw])
    rw [List.length_cons, Nat.succ_mul, List.sum_cons]
    omega

/-- The sparse converse including small u. The value u need only be
a lower bound for the prescribed sizes. -/
theorem sparse (sizes : List Nat) (u : Nat)
    (domain : labels.Nodup) (allX : ∀ x, x ∈ labels) (allR : ∀ r, r ∈ rows)
    (arity : 2 ≤ sizes.length) (pos : 0 < u) (big : ∀ v ∈ sizes, u ≤ v)
    (large : 2*sizes.sum ≤ labels.length) (avoid : Resolve.Avoids H sizes) :
    labels.length^u ≤ 2^(2184*rows.length) * sizes.sum^u := by
  have tk := Nat.le_trans (Nat.mul_le_mul_right u arity) (sum_floor sizes u big)
  have tq := Dense.sparse H labels rows sizes u allX domain allR (by omega) big large avoid
  by_cases hu : 4 ≤ u
  · let t := u/2
    obtain ⟨N, J, fit, pop, budgetJ, countJ⟩ :=
      encoding H labels rows sizes t domain allX allR (by omega)
        (fun v hv => Nat.le_trans (show 2*t ≤ u by unfold t; omega) (big v hv))
        (by unfold t; omega) (by unfold t; omega) (by unfold t; omega) (by omega) avoid
    exact Growth.growth labels.length N sizes.sum u t rows.length J (by omega)
      (by omega) hu rfl (by unfold t; omega) (by unfold t; omega) fit pop budgetJ countJ
  · have dup := Dense.repetitions H labels rows sizes domain allR
        (fun v hv => Nat.lt_of_lt_of_le pos (big v hv)) avoid
    have bound : labels.length ≤ 2^rows.length * sizes.sum :=
      Nat.le_trans dup (Nat.mul_le_mul_left _ (by omega))
    calc
      labels.length^u ≤ (2^rows.length * sizes.sum)^u := Nat.pow_le_pow_left bound _
      _ = 2^(rows.length*u) * sizes.sum^u := by rw [Nat.mul_pow, Nat.pow_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)))

end
end EqualUnions.Lower
