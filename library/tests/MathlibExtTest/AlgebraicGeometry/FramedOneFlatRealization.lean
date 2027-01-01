/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FramedOneFlatRealization

/-! Check flatness on transported sections and recover the frame by the inverse comparison. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry
open PerverseSheaves ComplexAnalytification CompactSupportBetti ProperBettiFunctoriality
open RelativeFramedLambdaFamilies RelativeLambdaPullbackSystems AdmissibleRelativeLambdaFamilies
open ProjectiveLineSystems BettiCharacteristicClasses FixedParameterLambdaModuli
open RelativeDifferentialForms LineBundleTaskContracts
open WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted

variable (X : ComplexScheme) [IsComplexVariety X] (d : ℕ)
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
    (S : ComplexScheme) (E : FixedFamily X x n P V d H D Q T.toProjectiveBundleTheory F 1 S)

local notation "R" => oneFlatRealization X d projective x n rank H ample P PC V F D Q T S E

example (U : (prod X S).left.Opens) (s : E.val.connection.object.val.obj (op U)) :
    ((tensorMap (R).bundle.hom (𝟙 (forms (projection X S) 2))).val.app (op U)).hom
      (E.val.connection.nabla1 U (E.val.connection.nabla0 U s)) = 0 := by
  rw [(R).operator1, (R).operator0, (R).flat.connection.integrable]

example :
    (Scheme.Modules.pullback (framingSection X S x).left).map (R).bundle.inv ≫ E.val.frame.hom =
      (R).flat.frame.hom := by
  rw [← (R).frame, ← Category.assoc, ← Functor.map_comp, (R).bundle.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
