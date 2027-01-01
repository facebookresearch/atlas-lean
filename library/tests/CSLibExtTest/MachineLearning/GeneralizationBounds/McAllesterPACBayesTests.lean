/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.GeneralizationBounds.McAllesterPACBayes

/-!
# Tests for McAllester's PAC-Bayes bound

Two hypotheses, true and false, guess a fair coin, with loss $1$ for a wrong guess and the
uniform prior: for $m \ge 2$ coins and $\delta > 0$, outside an event of outer probability at most
$\delta$, every posterior with finite divergence from the prior satisfies McAllester's bound, with
$\log(\sqrt{m}/\delta)$ and with $\log(m/\delta)$.

Both examples assume $m \ge 2$ and $\delta > 0$; every other hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.McAllesterPACBayesTests

open MeasureTheory ProbabilityTheory Real InformationTheory MathlibExt.Probability.PACBayes
open CSLibExt.MachineLearning.GeneralizationBounds
open scoped ENNReal

-- The uniform law on `Bool`.
private noncomputable def fair : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

-- The uniform law on `Bool` is a probability law.
private instance : IsProbabilityMeasure fair :=
  ⟨by
    simp only [fair, smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

-- The loss of guessing `θ` when the coin shows `z`.
private def guessLoss (θ z : Bool) : ℝ := if θ = z then 0 else 1

-- The loss takes values in `[0, 1]`.
private theorem guessLoss_mem (θ z : Bool) : guessLoss θ z ∈ Set.Icc 0 1 := by
  unfold guessLoss
  split_ifs <;> norm_num

/-- McAllester's bound with $\log(\sqrt{m}/\delta)$ for guessing a fair coin with the uniform
prior. -/
example (m : ℕ) [NeZero m] (hm : 2 ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m ↦ fair) {S | ¬ ∀ Q : Measure Bool, IsProbabilityMeasure Q →
      klDiv Q fair ≠ ⊤ → ∫ θ, risk guessLoss fair θ ∂Q ≤ ∫ θ, empiricalRisk guessLoss S θ ∂Q +
        √(((klDiv Q fair).toReal + Real.log (√m / δ)) / (2 * (m - 1)))} ≤ ENNReal.ofReal δ :=
  mcallester_pacBayes_sqrt fair fair guessLoss (measurable_of_countable _) guessLoss_mem m hm hδ

/-- McAllester's bound with $\log(m/\delta)$ for guessing a fair coin with the uniform prior. -/
example (m : ℕ) [NeZero m] (hm : 2 ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m ↦ fair) {S | ¬ ∀ Q : Measure Bool, IsProbabilityMeasure Q →
      klDiv Q fair ≠ ⊤ → ∫ θ, risk guessLoss fair θ ∂Q ≤ ∫ θ, empiricalRisk guessLoss S θ ∂Q +
        √(((klDiv Q fair).toReal + Real.log (m / δ)) / (2 * (m - 1)))} ≤ ENNReal.ofReal δ :=
  mcallester_pacBayes fair fair guessLoss (measurable_of_countable _) guessLoss_mem m hm hδ

end CSLibExtTest.MachineLearning.McAllesterPACBayesTests
