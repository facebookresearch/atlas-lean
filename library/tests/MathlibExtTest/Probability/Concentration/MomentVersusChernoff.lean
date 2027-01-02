/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.MomentVersusChernoff
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

/-! # The best moment bound and the best Chernoff bound: checks -/

open MeasureTheory ProbabilityTheory Real

namespace MathlibExtTest.Probability.MomentVersusChernoff

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

-- Markov's inequality for one power: the tail is at most `E[X ^ 2] / t ^ 2`.
example (hX : AEMeasurable X μ) (hX0 : 0 ≤ᵐ[μ] X) {t : ℝ} (ht : 0 < t) :
    μ {ω | t ≤ X ω} ≤ (∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ) / ENNReal.ofReal (t ^ 2) :=
  (measure_ge_le_iInf_moment_le_iInf_chernoff hX hX0 ht).1.trans (iInf_le _ 2)

-- The Chernoff bound for one `l > 0` follows, through the best moment bound.
example (hX : AEMeasurable X μ) (hX0 : 0 ≤ᵐ[μ] X) {t l : ℝ} (ht : 0 < t) (hl : 0 < l) :
    μ {ω | t ≤ X ω} ≤
      (∫⁻ ω, ENNReal.ofReal (exp (l * X ω)) ∂μ) / ENNReal.ofReal (exp (l * t)) := by
  obtain ⟨h1, h2⟩ := measure_ge_le_iInf_moment_le_iInf_chernoff hX hX0 ht
  exact h1.trans (h2.trans (iInf₂_le l hl))

-- The term `p = 0` of the moment bounds is the total mass, `1` for a probability measure.
example [IsProbabilityMeasure μ] {t : ℝ} :
    (∫⁻ ω, ENNReal.ofReal (X ω ^ 0) ∂μ) / ENNReal.ofReal (t ^ 0) = 1 := by
  simp

-- The comparison for one `l`, at `l = 0`: both sides are bounded by the total mass.
example (hX : AEMeasurable X μ) (hX0 : 0 ≤ᵐ[μ] X) {t : ℝ} (ht : 0 < t) :
    ⨅ p : ℕ, (∫⁻ ω, ENNReal.ofReal (X ω ^ p) ∂μ) / ENNReal.ofReal (t ^ p) ≤ μ Set.univ := by
  have h := iInf_lintegral_pow_div_le_lintegral_exp_div hX hX0 ht le_rfl
  simpa using h

-- A point mass at `a > 0`, with `t = a`: the moment bound for `p = 1` is `1`.
example {a : ℝ} (ha : 0 < a) :
    (∫⁻ x, ENNReal.ofReal (id x ^ 1) ∂(Measure.dirac a)) / ENNReal.ofReal (a ^ 1) = 1 := by
  rw [lintegral_dirac]
  simp only [id, pow_one]
  exact ENNReal.div_self (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top

end MathlibExtTest.Probability.MomentVersusChernoff
