/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.RestrictionRank

/-! # A unit equation forces rank zero -/

namespace MathlibExt.Geometry.MotionIncidences

example {d : ℕ} (T : Forms 4 d →ₗ[ℝ] ℝ) (hT : ∀ P, T P = 0) :
    Module.finrank ℝ (LinearMap.range T) = 0 := by
  have h := rank_le_of_two_forms T (MvPolynomial.isHomogeneous_one _ _)
    (MvPolynomial.isHomogeneous_one _ _) one_ne_zero one_ne_zero
    (isRelPrime_one_left) (by omega) (fun P _ => hT P)
  simpa using h

end MathlibExt.Geometry.MotionIncidences
