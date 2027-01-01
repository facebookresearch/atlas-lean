/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.GeometricEnvelopingYoneda

/-!
Check the actual precomposition map in every degree and the vanishing of the zero
coefficient on each section after transport to the specified Hom complex.
-/

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.GeometricPerfectDGYonedaModels
open MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
open MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts
open MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomModels
open scoped Simplicial

universe u
variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (C : ChartRestrictionSystem O)
  (D : ProperSpaceSituation.{u}) (B : AffineProperFamily D)
  (SB : ScalarLinearitySource B.ring (affineProperProjection D B))
  (UL : CochainLiftModel B.ring)
  (T : SmallPerfectTestModel O L J C SB UL)
  (F : DGFrame B.ring (oppositeCategory T.category))

variable {N : ShuffleAlgebraFunctor B.ring} {S : AffineScalarSystem N}
  (P : StrictPerfectSystem N S) (A : CommAlgCat.{u} B.ring)
  (Q : PullbackSystem.{u}) (FB : NativeFramePerfectTests O L J C D B SB UL T F)
  (SA : ScalarLinearitySource B.ring (baseCoefficientProjection D B A))
  (R : RawPullbackDGSource Q (coefficientSourceMap D B A) B.ring
    (affineProperProjection D B) (baseCoefficientProjection D B A) SB SA)

variable (V : TestPullbackDGSource R (frameTestCategory UL F) FB.functor)

open CochainComplex.HomComplex
open WantedExt.AlgebraicGeometry.ProperGeometricModuliRHomWanted

local notation "Y₀" =>
  native_geometric_enveloping_yoneda O L J C D B SB UL T F (N := N) A Q FB SA R V

example (E : qcohDGCategory O L J C SA) (r r' : F.diagram.obj ⦋0⦌)
    (n : ℤ) (a : DGHom B.ring n r r') :
    HEq (((Y₀).functor.obj E).toEnrichedFunctor.dgMap n (testGenerator UL F N A a))
      (dgPrecomp (LargeScalar B.ring) E.obj n
        (V.target.dgMap n (X := ULift.up (op r')) (Y := ULift.up (op r)) (ULift.up a))) := by
  refine ((Y₀).test_action E r r' n a).trans ?_
  exact heq_of_eq (dgRepresentable_dgMap (LargeScalar B.ring) E.obj _)

example (E : qcohDGCategory O L J C SA) (r : F.diagram.obj ⦋0⦌) (i : ℤ)
    (x : (((Y₀).functor.obj E).toEnrichedFunctor.obj (envelopeTest UL F N A r)).X i)
    (j j' : ℤ) (h : j + i = j') (U : EtaleChart (coefficientSpace D B A))
    (s : ((geometricTest O L J C D B SB UL T F A Q FB SA R V r).X j).val.obj (op U)) :
    let z := ((eqToHom ((Y₀).value_eq E r)).f i).hom
      (cochainEval (LargeScalar B.ring) x 0 i (add_zero i)
        (((Y₀).functor.obj E).toEnrichedFunctor.dgMap 0
          (scalarTestGenerator UL F N A (Y₀).coefficient r 0)))
    (((z : Cochain (geometricTest O L J C D B SB UL T F A Q FB SA R V r) E.obj i).v
      j j' h).val.app (op U)).hom s = 0 := by
  simpa only [map_zero, zero_smul] using (Y₀).scalar_action E r 0 i x j j' h U s
