/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RightHodgeSourceRequestsActualRightCoefficientOperator

/-!
# Right actions on the coefficient sheaf
-/

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.RightDifferentialModules
open MathlibExt.AlgebraicGeometry.RightDifferentialCoefficientModels
open WantedExt.AlgebraicGeometry.RightHodgeSourceRequests

variable (k : Type) [CommRing k] (M : Type) [TopologicalSpace M]
  (O : (Opens M)ᵒᵖ ⥤ CommAlgCat.{0} k)
  [HasSheafify (Opens.grothendieckTopology M) RingCat.{0}]
  (N : RightModule k M O)

/-- The unit operator induces the identity sheaf map. -/
example : (actual_right_coefficient_operator k M O
    ⟨fun _ ↦ 1, fun _ _ _ ↦ rfl⟩ N).map.asHom = 𝟙 _ := by
  ext U s
  have h : rightOperatorValue k M O U.unop 1 = 1 :=
    ((toSheafify (Opens.grothendieckTopology M) (rightOperatorPresheaf k M O)).app U).hom.map_one
  change rightOperatorValue k M O U.unop 1 • (show N.val.obj U from s) = s
  rw [h, one_smul]

/-- The right action of a product applies the first factor before the second. -/
example (P Q : NaturalOperator k M O) :
    (actual_right_coefficient_operator k M O
      ⟨fun U ↦ P.operator U * Q.operator U, by
        intro U V h
        rw [RingHom.map_mul, P.restriction, Q.restriction]⟩ N).map.asHom =
      (actual_right_coefficient_operator k M O P N).map.asHom ≫
        (actual_right_coefficient_operator k M O Q N).map.asHom := by
  ext U s
  exact rightAct_mul k M O N U.unop (P.operator U.unop) (Q.operator U.unop) s
