/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.DegreeSuspension

open CategoryTheory

example (R : AddCommGrpCat.{0}) (m : ℕ) :
    AlgebraicTopology.reducedSphereDegreeEndomorphism R (m + 1)
      (TopCat.sphereSuspensionHom m (𝟙 _)) = 𝟙 R := by
  rw [AlgebraicTopology.reducedSphereDegreeEndomorphism_sphereSuspensionHom,
    AlgebraicTopology.reducedSphereDegreeEndomorphism_id]

example (n : ℕ) : TopCat.sphereMapOfLinearIsometry.{0} n (LinearIsometry.id) = 𝟙 _ := rfl

example (x : EuclideanSpace ℝ (Fin 2)) :
    TopCat.coordinateNegation 1 {0} x 0 = -x 0 ∧ TopCat.coordinateNegation 1 {0} x 1 = x 1 := by
  simp [TopCat.coordinateNegation, LinearIsometryEquiv.piLpCongrRight_apply]
