/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauSpectrum

open Complex MetaMathlibExt

-- The constant term survives, but a negative frequency contributes only a bounded error.
example (v w : ℂ) : ∃ C : ℝ, ∀ a b : ℝ, a ≤ b →
    ‖(∫ t in a..b, v + w * exp (-(t * I))) - (↑(b - a) : ℂ) * v‖ ≤ C := by
  let u : Bool → ℝ := fun i ↦ if i then -1 else 0
  let z : Bool → ℂ := fun i ↦ if i then w else v
  have h (t : ℝ) : HasSum (fun i ↦ z i * exp (u i * ((0 : ℝ) + t * I)))
      (v + w * exp (-(t * I))) := by
    simpa [u, z, add_comm, Fintype.sum_bool] using
      hasSum_fintype (fun i ↦ z i * exp (u i * ((0 : ℝ) + t * I)))
  simpa [u, z, tsum_fintype] using norm_integral_sub_zero_frequency_le
    ((Set.toFinite _).image u) h
