/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.NonzeroHodgeFibres
import Batteries.Tactic.Lint

/-! At parameter one the comparison is the identity, not just a fibre automorphism. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open AlgebraicGeometry MathlibExt.AlgebraicGeometry
open PerverseSheaves ComplexAnalytification CompactSupportBetti ProperBettiFunctoriality
open RelativeLambdaPullbackSystems AdmissibleRelativeLambdaFamilies FramedLambdaFamilyFunctor
open ProjectiveLineSystems BettiCharacteristicClasses GeneralLinearFrameSchemes
open HodgeModuliSchemes FixedParameterLambdaModuli CoarseHodgeScaling
open WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted

example (X : ComplexScheme) [IsComplexVariety X] (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [IsProper X.hom] [IsNoetherian X.left] [IsIntegral X.left]
    (proj : ProjectiveSpace.IsProjective X) (x : scalarBase ⟶ X) (n : ℕ) (hn : 0 < n)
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
    (S : ScalingDescent X x n P V d H D Q T.toProjectiveBundleTheory F RP AP R C) :
    (nonzeroFibreScaling X d proj x n hn H ample P PC V F D Q T RP AP R C S 1 one_ne_zero).iso =
      Iso.refl _ := by
  have h1 : constantScalar (Units.mk0 1 one_ne_zero) = 1 := by
    apply (ScalingParameterTheory.units scalarBase).injective
    apply Units.ext
    have h := ScalingParameterTheory.multiply scalarBase 1 (complexParameterPoint 1)
    rw [← Hom.smul_def, one_smul, point_coordinate, map_one, mul_one] at h
    rw [constantScalar, Equiv.apply_symm_apply, ← h]
    exact map_one _
  have : Mono (complexParameterPoint 1).left :=
    mono_of_mono_fac (show (complexParameterPoint 1).left ≫ parameterLine.hom = 𝟙 _ from
      Over.w (complexParameterPoint 1))
  have : Mono (fibreInclusion C.scheme C.parameter (complexParameterPoint 1)) :=
    (Over.forget _).mono_of_mono_map (show Mono (pullback.fst C.parameter.left
      (complexParameterPoint 1).left) by infer_instance)
  let := S.action
  apply Iso.ext_inv
  apply (cancel_mono (fibreInclusion C.scheme C.parameter (complexParameterPoint 1))).mp
  rw [NonzeroFibreScaling.inverse, Iso.refl_inv, Category.id_comp]
  simp only [scaleMap, h1, MonObj.comp_one, ← Hom.smul_def, one_smul, Category.comp_id]

#print axioms nonzeroFibreScaling
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.NonzeroHodgeFibres
