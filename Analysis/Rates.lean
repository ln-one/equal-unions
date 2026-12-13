import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import EqualUnions.Paper

/-!
# Passing from a power bound to a rate

Corollary 5 measures growth in bits per row. Divide the natural
logarithm by log 2 before taking the limit superior. The estimates
hold at every sufficiently large height for each fixed parameter.
-/
namespace EqualUnions.Rate
open Filter Real Paper
noncomputable section

def growth (w : ℕ → ℕ) (q : ℕ) := log (w q) / (q * log 2)

theorem growth_nonneg (w : ℕ → ℕ) (q : ℕ) : 0 ≤ growth w q :=
  div_nonneg (log_natCast_nonneg _) (mul_nonneg (by positivity) (log_pos (by norm_num)).le)

def largest (P : ℕ → ℕ → Prop) (q : ℕ) := sSup {n | P n q}

def inverseLinear (C r : ℕ) (P : ℕ → ℕ → Prop) :=
  let R := limsup (growth (largest P)) atTop
  1 / ((C : ℝ) * r) ≤ R ∧ R ≤ (C : ℝ) / r

theorem from_exponential {C r : ℕ} {P : ℕ → ℕ → Prop} (cp : 0 < C) (rp : 0 < r)
    (bound : Exponential C r P) : inverseLinear C r P := by
  obtain ⟨Q, hQ⟩ := bound
  have powers : ∀ᶠ q in atTop, 2^q ≤ largest P q ^ (C*r) ∧ largest P q ^ r ≤ (2^q)^C := by
    filter_upwards [eventually_ge_atTop Q] with q hq
    obtain ⟨M, mem, best, lo, hi⟩ := hQ q hq
    have eq : largest P q = M :=
      (show IsGreatest {n | P n q} M from ⟨mem, fun _ h => best _ h⟩).csSup_eq
    rw [eq, ← pow_mul, Nat.mul_comm q C]
    exact ⟨lo, hi⟩
  have lp : 0 < log 2 := log_pos (by norm_num)
  have upper : ∀ᶠ q in atTop, growth (largest P) q ≤ (C : ℝ) / r := by
    filter_upwards [powers, eventually_ge_atTop 1] with q h qp
    have pos : 0 < q := qp
    have wp : 0 < largest P q := Nat.pos_of_ne_zero fun z => by
      have low := h.1
      rw [z, zero_pow (by positivity : C*r ≠ 0)] at low
      exact (Nat.two_pow_pos q).not_ge low
    have hi : (largest P q : ℝ)^r ≤ ((2 : ℝ)^q)^C := by exact_mod_cast h.2
    have logHi := log_le_log (by positivity) hi
    rw [log_pow, log_pow, log_pow] at logHi
    rw [growth, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [logHi]
  refine ⟨le_limsup_of_le (isBoundedUnder_of_eventually_le upper) ?_,
    limsup_le_of_le (isCoboundedUnder_le_of_le _ (growth_nonneg _)) upper⟩
  intro b hb
  obtain ⟨q, h, hq, hpos⟩ := (powers.and (hb.and (eventually_ge_atTop 1))).exists
  have pos : 0 < q := hpos
  apply le_trans _ hq
  have lo : (2 : ℝ)^q ≤ (largest P q : ℝ)^(C*r) := by exact_mod_cast h.1
  have logLo := log_le_log (by positivity) lo
  rw [log_pow, log_pow, Nat.cast_mul] at logLo
  rw [growth, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [logLo]

/-- The two rate bounds of Corollary 5, with a common absolute constant. -/
theorem rates :
    ∃ C : ℕ, 0 < C ∧
      (∀ r, 1 ≤ r → inverseLinear C r (fun n q => Disjoint.existsTable n r q)) ∧
      (∀ k, 2 ≤ k → inverseLinear C k (fun n q => Thin.Family n k q)) := by
  obtain ⟨C, cp, codes, families⟩ := Paper.rates
  exact ⟨C, cp, fun r hr => from_exponential cp hr (codes r hr),
    fun k hk => from_exponential cp (by omega) (families k hk)⟩

end
end EqualUnions.Rate
