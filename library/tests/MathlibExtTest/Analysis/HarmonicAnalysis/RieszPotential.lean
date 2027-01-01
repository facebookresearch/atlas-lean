/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.HarmonicAnalysis.RieszPotential

open MeasureTheory MathlibExt.Analysis.HarmonicAnalysis

-- The order-one potential of distance from the pole integrates one almost everywhere.
example (x : EuclideanSpace ℝ (Fin 2)) :
    rieszPotential ⟨1, by norm_num⟩ (fun y ↦ ‖x - y‖) x = ⊤ := by
  rw [rieszPotential_of_ae_nonneg (ae_of_all _ fun y ↦ norm_nonneg (x - y))]
  have h : (fun y ↦ ENNReal.ofReal (‖x - y‖ / ‖x - y‖)) =ᵐ[volume] fun _ ↦ 1 := by
    filter_upwards [volume.ae_ne x] with y hy
    rw [div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy.symm)), ENNReal.ofReal_one]
  norm_num [lintegral_congr_ae h, lintegral_one]

-- In three dimensions order one means dividing by the square of distance.
-- Cancelling this factor recovers the signed integral, with no extra constant.
example (x : EuclideanSpace ℝ (Fin 3)) {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : Integrable g) :
    rieszPotential ⟨1, by norm_num⟩ (fun y ↦ g y * ‖x - y‖ ^ 2) x = ↑(∫ y, g y) := by
  have h : (fun y ↦ g y * ‖x - y‖ ^ 2 / ‖x - y‖ ^ 2) =ᵐ[volume] g := by
    filter_upwards [volume.ae_ne x] with y hy
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy.symm)))
  rw [rieszPotential_of_integrable] <;> norm_num
  · rw [integral_congr_ae h]
  · exact hg.congr h.symm
