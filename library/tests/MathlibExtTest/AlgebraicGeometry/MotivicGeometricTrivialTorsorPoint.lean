/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MotivicGeometricTrivialTorsorPoint

/-!
# Tests for the trivial torsor point

Both tests fix a field `k`, a finite group `H` with constant-group geometry over `k`, a smooth
product system `P` over `k`, and a geometric approximation `G` of the classifying space of `H`.
Transporting the lift to the second stage appends a zero block to the identity vector.
Projecting this transported lift agrees with transporting its quotient point.
-/

namespace MathlibExtTest.AlgebraicGeometry.MotivicGeometricTrivialTorsorPoint

open CategoryTheory MathlibExt.AlgebraicGeometry
open FiniteTransferProductModels MotivicFinitePermutationModels MotivicGeometricClassifyingSpaces
open WantedExt.AlgebraicGeometry.MotivicCanonicalPowerWanted (geometricTrivialTorsorPoint)

variable {k H : Type} [Field k] [Group H] [Fintype H]
  [ConstantGroupGeometry (k := k) (H := H)] (P : SmoothProductSystem k)
  (G : GeometricApproximation (k := k) (H := H))

example :
    (geometricTrivialTorsorPoint k H P G).lift.left ≫ (G.transition 1).total.left ≫
      (G.step 2).openMap = P.unitIso.hom ≫ deltaVectorPoint ≫ zeroBlockMap 1 := by
  rw [G.affine_normalization, ← Category.assoc, BasedApproximation.normalization, Category.assoc]

example :
    ((geometricTrivialTorsorPoint k H P G).lift ≫ (G.transition 1).total) ≫
      (G.step 2).quotient.projection =
        ((geometricTrivialTorsorPoint k H P G).lift ≫ (G.step 1).quotient.projection) ≫
          (G.transition 1).base := by
  simp only [Category.assoc]
  exact congrArg ((geometricTrivialTorsorPoint k H P G).lift ≫ ·) (G.transition 1).projection

end MathlibExtTest.AlgebraicGeometry.MotivicGeometricTrivialTorsorPoint
