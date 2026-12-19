/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesActionAdmissibility

/-!
# Tests for action admissibility
-/

set_option backward.isDefEq.respectTransparency false

namespace MathlibExtTest.AlgebraicGeometry

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry
open PerverseSheaves ComplexAnalytification CompactSupportBetti ProperBettiFunctoriality
open RelativeFramedLambdaFamilies RelativeLambdaPullbackSystems RelativeDeRhamDifferential
open AdmissibleRelativeLambdaFamilies FramedLambdaFamilyFunctor
open ProjectiveLineSystems PolarizedHiggsStability BettiCharacteristicClasses
open RationalChernZeroHiggsBundles LambdaZeroHiggsComparison
open GeneralLinearFrameSchemes HodgeModuliSchemes FixedParameterLambdaModuli CoarseHodgeScaling

open WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted
open HodgeModuliSchemes CurveVectorBundles

section

variable
    (X : ComplexScheme) [IsComplexVariety X] (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [IsProper X.hom] [IsNoetherian X.left] [IsIntegral X.left]
    (projective : ProjectiveSpace.IsProjective X)
    (x : scalarBase ⟶ X) (n : ℕ) (rank : 0 < n)
    (H : LineBundle X.left) (ample : IsAmpleLine H)
    (P : PullbackSystem X x n) (PC : PullbackCoherence X x n P)
    (V : UnitFibreComparison X x n P)
    [IsComplexVariety (unitProduct X)] [SmoothOfRelativeDimension d (unitProduct X).hom]
    (F : FibreTests X x n P V d H)
    (D : ∀ (Y : ComplexScheme) [IsComplexVariety Y], DualizingComplex (space Y))
    (Q : ∀ {Y Z : ComplexScheme} [IsComplexVariety Y] [IsComplexVariety Z]
      (f : Y ⟶ Z) [IsProper f.left], ProperPullback (spaceMap f))
    (T : CharacteristicClassTheory D Q)

include projective rank ample PC

/-- Admissibility survives two successive changes of frame over an arbitrary base. -/
theorem twiceChangeFrame (S : ComplexScheme)
    (E : AdmissibleFamily X x n P V d H D Q T.toProjectiveBundleTheory F S)
    (g k : Aut (trivialBundle S.left n)) :
    IsAdmissible X x n P V d H D Q T.toProjectiveBundleTheory F
      ((E.val.changeFrame g).changeFrame k) := by
  have actions := actionAdmissibility X d projective x n rank H ample P PC V F D Q T
  exact actions.frame S ⟨E.val.changeFrame g, actions.frame S E g⟩ k

/-- Scaling also preserves admissibility after the frame has changed. -/
theorem scaleAfterChangeFrame (S : ComplexScheme)
    (E : AdmissibleFamily X x n P V d H D Q T.toProjectiveBundleTheory F S)
    (g : Aut (trivialBundle S.left n)) (a : Γ(S.left, ⊤)ˣ) :
    IsAdmissible X x n P V d H D Q T.toProjectiveBundleTheory F
      ((E.val.changeFrame g).scale a.val) := by
  have actions := actionAdmissibility X d projective x n rank H ample P PC V F D Q T
  exact actions.scale S ⟨E.val.changeFrame g, actions.frame S E g⟩ a

end

end MathlibExtTest.AlgebraicGeometry
