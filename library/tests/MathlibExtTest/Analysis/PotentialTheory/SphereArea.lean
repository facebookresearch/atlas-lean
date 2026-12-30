/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PotentialTheory.SphereArea

/-!
# Circle length and sphere area

Specialize the general formula, using the volumes of the unit disk and the unit three-ball.
-/

public section

open EuclideanSpace MeasureTheory Set

namespace MathlibExtTest.SphereArea

/-- **Circle length.** The circle of radius $s>0$ has length $2\pi s$. -/
theorem circle_length {s : ℝ} (hs : 0 < s) :
    (sphereAreaMeasure 2 s hs).real univ = 2 * Real.pi * s := by
  rw [(sphereArea_eq_unitBallVolume (n := 2) (by decide) hs).2]
  delta EuclideanLaplacian.unitBallVolume
  simp [measureReal_def, Real.pi_nonneg]

/-- **Area of a sphere in three dimensions.** A sphere of radius $s>0$ has area $4\pi s^2$. -/
theorem sphere_area_three {s : ℝ} (hs : 0 < s) :
    (sphereAreaMeasure 3 s hs).real univ = 4 * Real.pi * s ^ 2 := by
  have hball : EuclideanLaplacian.unitBallVolume 3 = Real.pi * 4 / 3 := by
    delta EuclideanLaplacian.unitBallVolume
    simp [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  rw [(sphereArea_eq_unitBallVolume (n := 3) (by decide) hs).2, hball]
  change 3 * (Real.pi * 4 / 3) * s ^ 2 = _
  ring

end MathlibExtTest.SphereArea
