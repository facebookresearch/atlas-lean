/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Analytic.RealTermwiseDerivatives
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Coefficients, radii and actual derivative sums of real power series -/

open Filter Topology FormalMultilinearSeries

namespace RealTermwiseDerivativesTest

private noncomputable def geom := formalMultilinearSeries_geometric ℝ ℝ
private noncomputable def g (x : ℝ) := (1 - x)⁻¹

private lemma g_series : HasFPowerSeriesOnBall g geom 0 geom.radius := by
  unfold g geom
  simpa only [formalMultilinearSeries_geometric_radius, Ring.inverse_eq_inv] using
    hasFPowerSeriesOnBall_inverse_one_sub ℝ ℝ

private lemma half_in : (1 / 2 : ℝ) ∈ Metric.eball 0 geom.radius := by
  rw [geom, formalMultilinearSeries_geometric_radius, ← ENNReal.ofReal_one, Metric.eball_ofReal]
  norm_num [Real.dist_eq]

private lemma coeff_geom (n : ℕ) : geom.coeff n = 1 := by
  simp [geom, formalMultilinearSeries_geometric_eq_ofScalars]

-- A second differentiation of 1+t+t²+… gives coefficient (4·3) at t².
example : (geom.iteratedRealDerivSeries 2).coeff 2 = 12 := by
  change ContinuousMultilinearMap.mkPiRing ℝ (Fin 2) _ (fun _ ↦ 1) = _
  simp only [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const_one, one_smul, coeff_geom]
  norm_num [Nat.descFactorial]

example : (geom.iteratedRealDerivSeries 3).radius = 1 := by
  rw [radius_iteratedRealDerivSeries, geom, formalMultilinearSeries_geometric_radius]

example : ((constFormalMultilinearSeries ℝ ℝ (7 : ℝ)).iteratedRealDerivSeries 4).radius = ⊤ := by
  rw [radius_iteratedRealDerivSeries, constFormalMultilinearSeries_radius]

-- Zero radius is not excluded: factorial-growth coefficients keep zero radius after differentiation.
example : ((ofScalars ℝ (fun n ↦ (n.factorial : ℝ))).iteratedRealDerivSeries 1).radius = 0 := by
  rw [radius_iteratedRealDerivSeries]
  apply ofScalars_radius_eq_zero_of_tendsto
  have h : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  refine h.congr' (.of_forall fun n ↦ ?_)
  change (n : ℝ) + 1 = ‖((n + 1).factorial : ℝ)‖ / ‖(n.factorial : ℝ)‖
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  simp [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity), Nat.factorial_ne_zero]

example : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * ((n + 2).descFactorial 2 : ℝ))
    (iteratedDeriv 2 g (1 / 2)) := by
  simpa [coeff_geom, nsmul_eq_mul, smul_eq_mul] using
    hasSum_iteratedRealDeriv_of_power_series g_series 2 half_in

example : DifferentiableAt ℝ g (1 / 2) ∧
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n) (deriv g (1 / 2)) := by
  obtain ⟨hd, hs, _⟩ := differentiableAt_and_hasSum_real_derivative g_series half_in
  exact ⟨by simpa using hd, by simpa [coeff_geom] using hs⟩

end RealTermwiseDerivativesTest
