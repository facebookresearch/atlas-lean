/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ThinShellBoundsKlartagLehec2025VarianceBound

open MeasureTheory
open scoped ENNReal
open MathlibExt.Probability.ThinShell

namespace MathlibExtTest.Probability.ThinShellBoundsKlartagLehec2025VarianceBound

/-- The mass outside a shell of width `t` around the sphere of radius `√n` is at most `C / t ^ 2`,
with one constant for every dimension and every isotropic log-concave measure. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∀ μ : Measure (EuclideanSpace ℝ (Fin n)), IsIsotropicLogConcave μ → ∀ t : ℝ, 0 < t →
      μ {x | t ≤ |‖x‖ - √(n : ℝ)|} ≤ ENNReal.ofReal (C / t ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := klartagLehec2025_variance_bound
  refine ⟨C, hC, fun n hn μ hμ t ht ↦ ?_⟩
  have ht2 : 0 < t ^ 2 := by positivity
  have h := (radius_fluctuation_le_normalized_variance hn μ).trans (hbound n hn μ hμ)
  have hsub : {x : EuclideanSpace ℝ (Fin n) | t ≤ |‖x‖ - √(n : ℝ)|} ⊆
      {x | ENNReal.ofReal (t ^ 2) ≤ ENNReal.ofReal ((‖x‖ - √(n : ℝ)) ^ 2)} := fun x hx ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (‖x‖ - √(n : ℝ))]
    exact pow_le_pow_left₀ ht.le hx 2
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div (by fun_prop)
    (ENNReal.ofReal_pos.2 ht2).ne' ENNReal.ofReal_ne_top).trans ?_)
  rw [ENNReal.ofReal_div_of_pos ht2]
  exact ENNReal.div_le_div_right h _

/-- The standard Gaussian measure on `ℝ³`, whose normalized radius variance is `2`, forces every
admissible constant `C > 0` in the theorem to satisfy `2 ≤ C`. -/
example : ∀ C : ℝ, 0 < C → (∀ n : ℕ, 0 < n →
    ∀ μ : Measure (EuclideanSpace ℝ (Fin n)), IsIsotropicLogConcave μ →
      normalizedRadiusVariance μ ≤ ENNReal.ofReal C) → 2 ≤ C := by
  intro C hC hbound
  obtain ⟨hiso, hvar⟩ := stdGaussian_isotropic_variance 3 (by norm_num)
  have h := hbound 3 (by norm_num) _ hiso
  rw [hvar, ← ENNReal.ofReal_ofNat] at h
  exact (ENNReal.ofReal_le_ofReal_iff hC.le).1 h

/-- The second moment of `‖x‖ ^ 2 - n` under an isotropic log-concave measure on `ℝⁿ`, `n ≥ 1`, is
at most `C * n`, with one constant for every dimension and every such measure. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∀ μ : Measure (EuclideanSpace ℝ (Fin n)), IsIsotropicLogConcave μ →
      ∫⁻ x, ENNReal.ofReal ((‖x‖ ^ 2 - (n : ℝ)) ^ 2) ∂μ ≤ ENNReal.ofReal (C * n) := by
  obtain ⟨C, hC, hbound⟩ := klartagLehec2025_variance_bound
  refine ⟨C, hC, fun n hn μ hμ ↦ ?_⟩
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have h := hbound n hn μ hμ
  rw [normalizedRadiusVariance, ENNReal.div_le_iff hn0 (ENNReal.natCast_ne_top n)] at h
  rwa [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_natCast]

end MathlibExtTest.Probability.ThinShellBoundsKlartagLehec2025VarianceBound
