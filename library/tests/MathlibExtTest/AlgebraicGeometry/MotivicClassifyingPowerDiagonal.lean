/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.MotivicClassifyingPowerDiagonal
import Batteries.Tactic.Lint

/-! # Tests for the shared classifying-space diagonal -/

open CategoryTheory
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels PointedMotivicModels PointedMotivicQuotients GeneralMotivicBundleThom
open MotivicGeometricClassifyingSpaces MotivicFinitePermutationModels
open WantedExt.AlgebraicGeometry.MotivicReducedPowerWanted (classifyingPowerDiagonal)

variable {k : Type} [Field k] {ell : ℕ}
  [ConstantGroupGeometry (k := k) (H := Equiv.Perm (Fin ell))]
  (G : GeometricApproximation (k := k) (H := Equiv.Perm (Fin ell)))
  (X Y : PointedSpaces (k := k))

-- The shared coordinate can come from any finite stage of the geometric approximation.
example (i : ℕ) (U : (SmoothScheme k)ᵒᵖ) (n : SimplexCategoryᵒᵖ)
    (x : (X.right.obj U).obj n) (y : (Y.right.obj U).obj n)
    (z : (((pointedSequence G).obj i).right.obj U).obj n) :
    let B := geometricClassifyingSpace G
    let b := ((stageMap G i).right.app U).app n z
    (((classifyingPowerDiagonal (G := G) X Y).map.right.app U).app n)
      (smashSection (smash X Y) B n U (smashSection X Y n U x y) b) =
      smashSection (smash X B) (smash Y B) n U
        (smashSection X B n U x b) (smashSection Y B n U y b) :=
  (classifyingPowerDiagonal (G := G) X Y).normalization U n x y _

-- The collapsed point is preserved as a map of pointed motivic spaces.
example : (smash (smash X Y) (geometricClassifyingSpace G)).hom ≫
    (classifyingPowerDiagonal (G := G) X Y).map.right =
    (smash (smash X (geometricClassifyingSpace G)) (smash Y (geometricClassifyingSpace G))).hom :=
  Under.w _

#print axioms WantedExt.AlgebraicGeometry.MotivicReducedPowerWanted.classifyingPowerDiagonal
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.MotivicClassifyingPowerDiagonal
