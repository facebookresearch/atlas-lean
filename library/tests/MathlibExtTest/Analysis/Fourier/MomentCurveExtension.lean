/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.MomentCurveExtension
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

open MathlibExt.Geometry.Polytope MeasureTheory MomentCurve
open scoped ENNReal

variable {n : ℕ}

-- Check the sign, factor of 2π and indexing of all powers, starting with the linear term.
example (J : Set ℝ) (g : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    extension J g x = ∫ t in J, g t * Complex.exp
      (↑(2 * Real.pi * ∑ i : Fin n, x i * t ^ (i.val + 1)) * Complex.I) := by
  simp only [extension_apply, PiLp.inner_apply, RCLike.inner_apply', conj_trivial,
    momentCurve_apply, Real.fourierChar_apply]

variable (c x : EuclideanSpace ℝ (Fin n)) (R : Set.Ioi (0 : ℝ))

example : ballWeight c R c = 1 := by simp [ballWeight_apply]

-- The weight does not cut off at the boundary of the open ball.
example (hx : dist x c = R) :
    ballWeight c R x = ENNReal.ofReal (1 / (2 : ℝ) ^ (100 * n)) := by
  rw [ballWeight_apply, hx, div_self (ne_of_gt R.property), one_add_one_eq_two]

variable (p : Set.Ici (1 : ℝ)) (F : EuclideanSpace ℝ (Fin n) → ℂ)

-- At the endpoint p = 1 the density multiplies |F| on the entire space.
example (hF : Measurable F) : weightedLpNorm c R ⟨1, le_rfl⟩ F =
    ∫⁻ x, ballWeight c R x * ‖F x‖ₑ := by
  have hw : Measurable (ballWeight c R) := by
    rw [funext (ballWeight_apply c R)]
    fun_prop
  rw [weightedLpNorm_eq, ENNReal.ofReal_one,
    eLpNorm_one_eq_lintegral_eNorm hF.aestronglyMeasurable]
  exact lintegral_withDensity_eq_lintegral_mul volume hw hF.eNorm

example (hF : ¬ AEStronglyMeasurable F (volume.withDensity (ballWeight c R))) :
    weightedLpNorm c R p F = ∞ := by
  rw [weightedLpNorm_eq, eLpNorm_of_not_aestronglyMeasurable hF]

-- Ball volume scales the integral, not the norm after taking the p-th root.
example : weightedLpNormSharp c R p F =
    (volume (Metric.ball c R))⁻¹ ^ (1 / (p : ℝ)) * weightedLpNorm c R p F := by
  have hp : 0 < (p : ℝ) := lt_of_lt_of_le zero_lt_one p.property
  rw [weightedLpNormSharp_eq, weightedLpNorm_eq,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top (ENNReal.ofReal_ne_zero_iff.mpr hp)
      ENNReal.ofReal_ne_top,
    smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hp.le]
