/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.WittNativeLoopActions
import all MathlibExt.AlgebraicGeometry.PerfectFpqcTestCovers
import all MathlibExt.AlgebraicGeometry.WittLoopCoefficientEqualizers
import all MathlibExt.AlgebraicGeometry.WittLoopQuotientActions
import all MathlibExt.AlgebraicGeometry.WittLoopSheafAction
import Batteries.Tactic.Lint

/-! Changing a representative on the right does not change the result of acting on the left. -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.RelativeWittLoopTests
open MathlibExt.AlgebraicGeometry.RelativeWittLoopCorrespondences
open MathlibExt.AlgebraicGeometry.WittQuotientActionModels

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k]
  (B : Type) [CommRing B] [Algebra (WittVector p k) B] (pi : B)
  (G : Over (Spec (.of B))) [GrpObj G]

example (R : PerfectAlgebra p k) (g h : (loopSets p k B pi G).obj R)
    (u : (positiveSets p k B G).obj R) :
    (rawLeftMultiplication p k B pi G).action.app R
        (g, (quotient p k B pi G).app R (h * (inclusion p k B pi G).app R u)) =
      (quotient p k B pi G).app R (g * h) := by
  rw [quotient_translate, (rawLeftMultiplication p k B pi G).on_loops]

example (H : LoopDescent p k B pi G) (R : PerfectAlgebra p k) (g h : (loopSets p k B pi G).obj R) :
    (sheafifyLeftMultiplication p k B pi G H (rawLeftMultiplication p k B pi G)).action.app
        (Opposite.op (Opposite.op R))
          (g, (quotientUnit p k B pi G).app (Opposite.op (Opposite.op R))
            ((quotient p k B pi G).app R h)) =
      (quotientUnit p k B pi G).app (Opposite.op (Opposite.op R))
        ((quotient p k B pi G).app R (g * h)) := by
  rw [(sheafifyLeftMultiplication p k B pi G H (rawLeftMultiplication p k B pi G)).normalized,
    (rawLeftMultiplication p k B pi G).on_loops]

#print axioms MathlibExt.AlgebraicGeometry.WittQuotientActionModels.rawLeftMultiplication
#print axioms MathlibExt.AlgebraicGeometry.WittQuotientActionModels.sheafifyLeftMultiplication
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.WittLoopQuotientActions
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.WittLoopSheafAction
#print axioms MathlibExt.AlgebraicGeometry.RelativeWittLoopTests.rationalMap_equalizer
#print axioms MathlibExt.AlgebraicGeometry.RelativeWittLoopTests.integralMap_equalizer
#print axioms MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels.CoefficientData.flat
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.WittLoopCoefficientEqualizers
#print axioms MathlibExt.AlgebraicGeometry.RelativeWittLoopTests.fpqcCoverage
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.PerfectFpqcTestCovers

open MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
open WantedExt.AlgebraicGeometry.WittQuotientActions

section Native

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (B : Type) [CommRing B]
  [IsDomain B] [Algebra (WittVector p k) B] (pi : B) (C : CoefficientData p k B pi)
  (G : Over (Spec (.of B))) [GrpObj G] [IsAffineHom G.hom] [LocallyOfFinitePresentation G.hom]
  [Smooth G.hom] [GeometricallyConnected G.hom]

noncomputable example : QuotientActions p k B pi G := nativeLoopQuotientActions p k B pi C G

example (R : PerfectAlgebra p k) (u : (positiveSets p k B G).obj R)
    (h : (loopSets p k B pi G).obj R) :
    let A := nativeLoopQuotientActions p k B pi C G
    let T := Opposite.op (Opposite.op R)
    (positiveAction p k B pi G A).app T (u, (quotientUnit p k B pi G).app T
      ((quotient p k B pi G).app R h)) = (quotientUnit p k B pi G).app T
        ((quotient p k B pi G).app R ((inclusion p k B pi G).app R u * h)) := by
  intro A T
  change A.sheaf.action.app T ((inclusion p k B pi G).app R u, (quotientUnit p k B pi G).app T
      ((quotient p k B pi G).app R h)) = _
  rw [A.sheaf.normalized, A.raw.on_loops]

end Native

#print axioms WantedExt.AlgebraicGeometry.WittQuotientActions.nativeLoopQuotientActions
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.WittNativeLoopActions
