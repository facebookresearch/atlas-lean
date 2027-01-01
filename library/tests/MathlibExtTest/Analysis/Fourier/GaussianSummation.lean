/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.GaussianSummation

/-! # Checks for the angular normalization of Gaussian summation -/

open AngularFourier Filter MeasureTheory
open scoped BoundedContinuousFunction Topology

-- In dimension zero the normalizing factor disappears and both functions are integrable.
example (f : EuclideanSpace ℝ (Fin 0) →ᵇ ℂ) : f 0 = ∫ ξ, fourier f ξ := by
  simpa using (gaussian_summation_at_zero f Integrable.of_finite Integrable.of_finite).2

-- On the line the damped integral has exactly the normalization of the angular inverse.
example (f : EuclideanSpace ℝ (Fin 1) →ᵇ ℂ) (hf : Integrable f) (hF : Integrable (fourier f)) :
    Tendsto (fun a : ℝ ↦ fourierInv (fun ξ ↦ Real.exp (-(‖a • ξ‖ ^ 2) / 4) • fourier f ξ) 0)
      (𝓝[>] 0) (𝓝 (f 0)) := by
  simpa [fourierInv_eq_integral] using (gaussian_summation_at_zero f hf hF).1
