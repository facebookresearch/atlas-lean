/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.SphericalBessel

namespace MathlibExtTest.Analysis.SpecialFunctions.SphericalBessel

open MathlibExt.Analysis.SpecialFunctions.SphericalBessel

-- The zero function solves the spherical Bessel equation of every order.
example (ℓ : ℕ) : IsSphericalBesselSolution ℓ (fun _ => 0) := fun _ _ => by simp

-- A nonzero constant does not solve the equation of order `0`: at `s = 1` the left side is `1`.
example : ¬ IsSphericalBesselSolution 0 (fun _ => 1) := by
  intro h
  simpa using (h 1 one_pos).2.2

-- At `s = 2` the normalization factor `√(π / (2 s))` is `√(π / 4)`, and the order is `ℓ + 1/2`.
example (ℓ : ℕ) :
    sphericalBesselJ ℓ 2 =
      (Real.sqrt (Real.pi / 4) : ℂ) * MetaMathlibExt.besselJ ((ℓ : ℝ) + 1 / 2) 2 := by
  norm_num [sphericalBesselJ]

end MathlibExtTest.Analysis.SpecialFunctions.SphericalBessel
