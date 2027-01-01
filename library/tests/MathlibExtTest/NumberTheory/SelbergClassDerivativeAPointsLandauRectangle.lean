/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauRectangle

open Complex MetaMathlibExt RectilinearRectangle

-- With one interior zero the coefficient has the positive orientation.
example {f W : ℂ → ℂ} {w : ℂ} (hf : AnalyticOnNhd ℂ f (ofBounds 0 1 0 1).carrier)
    (hW : AnalyticOnNhd ℂ W (ofBounds 0 1 0 1).carrier)
    (hs : ∀ z, z = w ↔ z ∈ (ofBounds 0 1 0 1).carrier ∧ f z = 0)
    (hw : 0 < w.re ∧ w.re < 1 ∧ 0 < w.im ∧ w.im < 1) :
    (ofBounds 0 1 0 1).boundaryIntegral (fun z ↦ W z * logDeriv f z) =
      (2 * Real.pi : ℂ) * I * ((analyticOrderNatAt f w : ℂ) * W w) := by
  simpa using boundaryIntegral_mul_logDeriv (S := {w}) hf hW
    (by simpa using hs) (by simpa using hw)
