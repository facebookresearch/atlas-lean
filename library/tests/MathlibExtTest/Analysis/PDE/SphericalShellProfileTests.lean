/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.PDE.SphericalShellProfile

/-!
# Tests for the radial harmonic profile between two isothermal spheres

For `a = 1`, `b = 2`, `Tᵢ = 1` and `Tₒ = 0` the profile is `T r = 2 / r - 1`. The theorem gives
the value `1` at the point `e₀` of norm one and the value `0` at `2 e₀`, of norm two, and the
profile is harmonic on the shell `1 < ‖x‖ < 2`.
-/

open Metric
open MathlibExt.Analysis.AMR22Problem3027Wanted (IsHarmonicOn)
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)
open MathlibExt.Analysis.PDE.SphericalShellProfile

namespace SphericalShellProfileTests

/-- For `a = 1`, `b = 2`, `Tᵢ = 1`, `Tₒ = 0`, the profile is `2 / r - 1` for `r ≠ 0`. -/
example (r : ℝ) (hr : r ≠ 0) :
    (1 : ℝ) + (1 - 0) * (1 * 2 / (r * (2 - 1)) - 2 / (2 - 1)) = 2 / r - 1 := by
  field_simp
  ring

/-- The profile is harmonic on the shell `1 < ‖x‖ < 2`. -/
example : IsHarmonicOn (ball (0 : Rn 3) 2 \ closedBall 0 1)
    (fun x => (1 : ℝ) + (1 - 0) * (1 * 2 / (‖x‖ * (2 - 1)) - 2 / (2 - 1))) :=
  (radial_profile_between_spheres (a := 1) (b := 2) (Ti := 1) (To := 0) one_pos one_lt_two).1

/-- The value on the inner sphere: `1` at the unit vector `e₀`. -/
example : (1 : ℝ) + (1 - 0) * (1 * 2 / (‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ * (2 - 1)) -
    2 / (2 - 1)) = 1 :=
  (radial_profile_between_spheres (a := 1) (b := 2) (Ti := 1) (To := 0) one_pos
    one_lt_two).2.2.1 _ (by simp)

/-- The value on the outer sphere: `0` at `2 e₀`. -/
example : (1 : ℝ) + (1 - 0) * (1 * 2 / (‖EuclideanSpace.single (0 : Fin 3) (2 : ℝ)‖ * (2 - 1)) -
    2 / (2 - 1)) = 0 :=
  (radial_profile_between_spheres (a := 1) (b := 2) (Ti := 1) (To := 0) one_pos
    one_lt_two).2.2.2 _ (by simp)

end SphericalShellProfileTests
