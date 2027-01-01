/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Concentration.BennettInequality

/-!
# Tests for Bennett's inequality

* A fair sign $X = \pm 1$, with $b = 1$ and $v = 1$: for every $\varepsilon \ge 0$, the
  probability $\Pr[X \ge \varepsilon]$ is at most
  $\exp\big(-((1 + \varepsilon)\log(1 + \varepsilon) - \varepsilon)\big)$.
* With $b = 0$ and $v = 1$, the deviation $\sqrt{2\log(1/\delta)}$ makes
  $\exp(-\varepsilon^2/2)$ at most $\delta$.

The examples assume only $\varepsilon \ge 0$ and $0 < \delta < 1$; every hypothesis of the theorems
that they apply is proved.
-/

namespace MathlibExtTest.Probability.BennettInequalityTests

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

-- The law of a fair sign.
private noncomputable def sign : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1)

-- The law of a fair sign is a probability law.
private instance : IsProbabilityMeasure sign :=
  ⟨by simp [sign, ENNReal.inv_two_add_inv_two]⟩

-- Integrals under the law of a fair sign are averages of two values.
private theorem integral_sign (f : ℝ → ℝ) : ∫ x, f x ∂sign = (f 1 + f (-1)) / 2 := by
  rw [sign, integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure (by simp))
      ((integrable_dirac eNorm_lt_top).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Bennett's bound for a fair sign, with $b = 1$ and $v = 1$. -/
example {ε : ℝ} (hε : 0 ≤ ε) :
    sign.real {x | ε ≤ x} ≤ exp (-(1 / 1 ^ 2) * ((1 + 1 * ε / 1) * log (1 + 1 * ε / 1) -
      1 * ε / 1)) := by
  have hcap : ∀ᵐ x ∂sign, x ≤ 1 := by
    rw [sign, ae_add_measure_iff, Measure.ae_ennreal_smul_measure_iff (by simp),
      Measure.ae_ennreal_smul_measure_iff (by simp)]
    exact ⟨(ae_dirac_iff measurableSet_Iic).2 (by norm_num),
      (ae_dirac_iff measurableSet_Iic).2 (by norm_num)⟩
  have habs : ∀ᵐ x ∂sign, ‖x‖ ≤ 1 := by
    rw [sign, ae_add_measure_iff, Measure.ae_ennreal_smul_measure_iff (by simp),
      Measure.ae_ennreal_smul_measure_iff (by simp)]
    exact ⟨(ae_dirac_iff (measurableSet_le measurable_norm measurable_const)).2 (by norm_num),
      (ae_dirac_iff (measurableSet_le measurable_norm measurable_const)).2 (by norm_num)⟩
  have hX : MemLp (fun x : ℝ ↦ x) 2 sign := MemLp.of_bound aestronglyMeasurable_id 1 habs
  refine (measureReal_ge_le_bennett measurable_id.aemeasurable one_pos one_pos hcap
    (fun t ht ↦ integral_exp_le_of_le hX one_pos ht hcap ?_ ?_) hε).1
  · rw [integral_sign]
    norm_num
  · rw [integral_sign]
    norm_num

/-- With $b = 0$ and $v = 1$, the Bernstein bound at $\sqrt{2 \log(1/\delta)}$ is at most
$\delta$. -/
example {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    exp (-(√(2 * 1 * log (1 / δ)) + 2 / 3 * 0 * log (1 / δ)) ^ 2 /
      (2 * (1 + 0 * (√(2 * 1 * log (1 / δ)) + 2 / 3 * 0 * log (1 / δ)) / 3))) ≤ δ :=
  exp_bernstein_inversion_le le_rfl zero_le_one (Or.inr one_ne_zero) hδ0 hδ1

end MathlibExtTest.Probability.BennettInequalityTests
