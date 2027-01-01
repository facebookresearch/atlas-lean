/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.CoarseHodgeScalingDescent
import Batteries.Tactic.Lint

/-! Tests of the descended action on scheme-valued points. -/

open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry PerverseSheaves ComplexAnalytification CompactSupportBetti
open ProperBettiFunctoriality RelativeLambdaPullbackSystems AdmissibleRelativeLambdaFamilies
open FramedLambdaFamilyFunctor ProjectiveLineSystems BettiCharacteristicClasses
open GeneralLinearFrameSchemes HodgeModuliSchemes
open WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted

noncomputable section

variable (X : ComplexScheme) [IsComplexVariety X] (d : ℕ)
  [SmoothOfRelativeDimension d X.hom] [IsProper X.hom] [IsNoetherian X.left] [IsIntegral X.left]
  (proj : ProjectiveSpace.IsProjective X) (x : scalarBase ⟶ X) (n : ℕ) (rank : 0 < n)
  (H : LineBundle X.left) (ample : IsAmpleLine H)
  (P : PullbackSystem X x n) (PC : PullbackCoherence X x n P)
  (V : UnitFibreComparison X x n P)
  [IsComplexVariety (unitProduct X)] [SmoothOfRelativeDimension d (unitProduct X).hom]
  (F : FibreTests X x n P V d H)
  (D : ∀ (Y : ComplexScheme) [IsComplexVariety Y], DualizingComplex (space Y))
  (Q : ∀ {Y Z : ComplexScheme} [IsComplexVariety Y] [IsComplexVariety Z]
    (f : Y ⟶ Z) [IsProper f.left], ProperPullback (spaceMap f))
  (T : CharacteristicClassTheory D Q)
  (RP : ReindexingProofs X x n P V d H D Q T.toProjectiveBundleTheory F)
  (AP : ActionAdmissibility X x n P V d H D Q T.toProjectiveBundleTheory F)
  [FrameTheory 1] [ScalingParameterTheory] [FrameTheory n]
  (R : HodgeRepresentation X x n P V d H D Q T.toProjectiveBundleTheory F RP AP)
  (C : HodgeQuotient X x n P V d H D Q T.toProjectiveBundleTheory F RP AP R)
  (S : ComplexScheme) (a : S ⟶ frameScheme 1)

local notation "descent" => coarseScalingDescent X d proj x n rank H ample P PC V F D Q T RP AP R C

-- Scaling a lifted point before or after forgetting the frame gives the same point.
example (y : S ⟶ R.scheme) :
    lift a (y ≫ C.quotient) ≫ (descent).action.smul =
      lift a y ≫ R.scalingAction.smul ≫ C.quotient := by
  rw [(descent).quotient, lift_whiskerLeft_assoc]

-- No lift is needed for the parameter formula.
example (z : S ⟶ C.scheme) :
    (lift a z ≫ (descent).action.smul ≫ C.parameter).left.appTop.hom parameterCoordinate =
      (ScalingParameterTheory.units S a).val * (z ≫ C.parameter).left.appTop.hom
        parameterCoordinate := by
  rw [(descent).parameter, lift_whiskerLeft_assoc, ScalingParameterTheory.multiply]

#print axioms coarseScalingDescent
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.CoarseHodgeScalingDescent
