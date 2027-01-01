/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

/-! # Inferring risk aversion from quadratic-score reports at two stakes -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RiskAverseBrierReport
open Real Set

/-- **Expected disutility of a binary probability report.** If the event has probability
$p$, the squared error of report $x$ is $(1-x)^2$ on occurrence and $x^2$ otherwise.
A forecaster minimizing expected exponential disutility with risk sensitivity $c>0$ and
payment stake $s>0$ therefore minimizes the following quantity with $t=cs$. The payments
are scored directly, not converted into chances at a fixed monetary prize.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, gives a quadratic
scoring rule. The exponential evaluation of scaled binary errors is defined here. -/
def disutility (p t x : ℝ) := p * exp (t * (1 - x) ^ 2) + (1 - p) * exp (t * x ^ 2)

/-- **Interior optimal quotes identify belief and risk sensitivity across two stakes.**
For $0<p<1$ and $t>0$, an interior report $x$ minimizes expected disutility on $[0,1]$
exactly when its log odds plus $t(2x-1)$ equal the belief's log odds. In that case the
optimal report is unique. For optimal interior reports $x,y$ at positive stakes $s,v$
with $s(2x-1)≠v(2y-1)$, the risk sensitivity equals the difference of the reports' log
odds (second minus first) divided by that difference in stake-weighted displacements
(first minus second). The corrected odds from either observation then recover the belief.
No inference is asserted for coincident stake-weighted displacements.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, describes scoring
under linear expectations. The two-stake incentive and identification test is derived here. -/
theorem identify (p : ℝ) (belief : p ∈ Ioo 0 1) :
    let best := fun t x => ∀ z ∈ Icc (0 : ℝ) 1, disutility p t x ≤ disutility p t z
    let odds := fun x : ℝ => log x - log (1 - x)
    (∀ t > 0,∀ x ∈ Ioo (0 : ℝ) 1, (best t x ↔ odds p=odds x + t * (2 * x - 1)) ∧
      (best t x → ∀ z : ℝ, z ≠ x → disutility p t x < disutility p t z)) ∧
      ∀ c > 0,∀ s > 0,∀ v > 0,∀ x ∈ Ioo (0 : ℝ) 1,∀ y ∈ Ioo (0 : ℝ) 1,
        best (c * s) x → best (c * v) y → s * (2 * x - 1) ≠ v * (2 * y - 1) →
          c=(odds y - odds x) / (s * (2 * x - 1) - v * (2 * y - 1)) ∧
          p=exp (odds x + c * s * (2 * x - 1)) / (1 + exp (odds x + c * s * (2 * x - 1))) := by
  intro best odds
  have negp := sub_pos.mpr belief.2
  have rule t (tp : 0 < t) x (xi : x ∈ Ioo (0 : ℝ) 1) :
      (best t x ↔ odds p=odds x + t * (2 * x - 1)) ∧
      (best t x → ∀ z : ℝ, z ≠ x → disutility p t x < disutility p t z) := by
    let a := p * exp (t * (1 - x) ^ 2); let b := (1 - p) * exp (t * x ^ 2)
    have ap : 0 < a := mul_pos belief.1 (exp_pos _); have bp : 0 < b := mul_pos negp (exp_pos _)
    have nx := sub_pos.mpr xi.2
    have necessity (opt : best t x) : b * x=a * (1 - x) := by
      have localMin : IsLocalMin (disutility p t) x :=
        (show IsMinOn (disutility p t) (Icc 0 1) x from opt).isLocalMin (Icc_mem_nhds xi.1 xi.2)
      have deriv : HasDerivAt (disutility p t) (2 * t * (b * x - a * (1 - x))) x := by
        unfold disutility; dsimp [a, b]
        have d := (((((hasDerivAt_id x).const_sub 1).pow 2).const_mul t).exp.const_mul p).add
          ((((hasDerivAt_id x).pow 2).const_mul t).exp.const_mul (1 - p))
        convert d using 1
        · rfl
        · dsimp [id, Pi.pow_apply, Pi.add_apply]; ring
      have z := localMin.hasDerivAt_eq_zero deriv; rcases mul_eq_zero.mp z with no|yes
      · exact (absurd no (by positivity))
      · exact sub_eq_zero.mp yes
    have strict (eq : b * x=a * (1 - x)) z (ne : z ≠ x) : disutility p t x < disutility p t z := by
      let f := t * ((1 - z) ^ 2 - (1 - x) ^ 2); let g := t * (z ^ 2 - x ^ 2)
      have lowerA := mul_le_mul_of_nonneg_left (add_one_le_exp f) ap.le
      have lowerB := mul_le_mul_of_nonneg_left (add_one_le_exp g) bp.le
      have sum : disutility p t z=a * exp f + b * exp g := by
        dsimp [disutility, a, b, f, g]; simp_rw [mul_assoc,← exp_add]; congr 2 <;> ring_nf
      have surplus : a * f + b * g=(a + b) * t * (z - x) ^ 2 := by
        dsimp [f, g]; linear_combination 2 * t * (z - x) * eq
      change a + b < _; rw [sum]; linarith only [lowerA, lowerB, surplus,
        mul_pos (mul_pos (add_pos ap bp) tp) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    have logRule : b * x=a * (1 - x) ↔ odds p=odds x + t * (2 * x - 1) := by
      rw [← log_injOn_pos.eq_iff (mul_pos bp xi.1) (mul_pos ap nx)]
      dsimp [odds, a, b]; rw [log_mul (mul_pos negp (exp_pos _)).ne' xi.1.ne',
        log_mul (mul_pos belief.1 (exp_pos _)).ne' nx.ne', log_mul negp.ne' (exp_pos _).ne',
        log_mul belief.1.ne' (exp_pos _).ne', log_exp, log_exp]
      constructor <;> intro e <;> linarith only [e]
    refine ⟨⟨fun opt => logRule.1 (necessity opt), ?_⟩, fun opt => strict (necessity opt)⟩
    intro e z _; by_cases same : z=x
    · rw [same]
    · exact (strict (logRule.2 e) z same).le
  refine ⟨rule, ?_⟩; intro c cp s sp v vp x xx y yy hx hy ne
  have ex := (rule _ (mul_pos cp sp) _ xx).1.1 hx; have ey := (rule _ (mul_pos cp vp) _ yy).1.1 hy
  refine ⟨(eq_div_iff (sub_ne_zero.mpr ne)).2 (by linarith only [ex, ey]), ?_⟩
  rw [← ex]; dsimp [odds]; rw [exp_sub, exp_log belief.1, exp_log negp]; field_simp [negp.ne']; ring

end MathlibExt.GameTheory.RiskAverseBrierReport
