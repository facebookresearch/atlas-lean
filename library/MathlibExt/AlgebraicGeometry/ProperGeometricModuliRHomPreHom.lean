/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomModels
import MathlibExt.CategoryTheory.DGModuleHomotopyEquivalence

/-!
# Precomposition with the comparison at a proper geometric moduli point

A point of the proper DG-moduli is presented by a weak comparison `X ⟶ W` of projective modules
over the enveloping category, from its lifted projective module `X` to the projective replacement
`W` of its geometric module. Precomposition with this comparison is a quasi-isomorphism of Hom
complexes `Hom(W, W) ⟶ Hom(X, W)`.

References: Toen--Vaquie math/0503269v5, Sections3.1/3.3/3.5 and the
restricted-Yoneda/derived tensor background cited there. Native
proper-flat-finitely-presented algebraic-space source adaptation is
explicit work, at Stacks03G8/06YY/0DLD/0DLE and AxiomMath/Stacks
c496df0d9beea9deaeabcea8492605f9a0a2313b. No unrestricted equivalence
with absolute perfect complexes on a singular proper source is stated.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.ProperGeometricModuliRHomWanted

open _root_.CategoryTheory _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGModuleHomotopyEquivalence
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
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
  {N : ShuffleAlgebraFunctor B.ring} {S : AffineScalarSystem N}
  (P : StrictPerfectSystem N S) (A : CommAlgCat.{u} B.ring)
  (Q : PullbackSystem.{u}) (FB : NativeFramePerfectTests O L J C D B SB UL T F)
  (SA : ScalarLinearitySource B.ring (baseCoefficientProjection D B A))
  (R : RawPullbackDGSource Q (coefficientSourceMap D B A) B.ring
    (affineProperProjection D B) (baseCoefficientProjection D B A) SB SA)
  (V : TestPullbackDGSource R (frameTestCategory UL F) FB.functor)
  (Y : GeometricEnvelopingYoneda O L J C D B SB UL T F (N := N) A Q FB SA R V)
  (I : CofibrantReplacement (qcohDGCategory O L J C SA))
  (Z : EnrichedModuleReplacementDiagram (qcohDGCategory O L J C SA)
    (largeOrdinaryEnvelope UL F N A) Y.functor I)
  {E : ((underivedModuliFunctor F P).obj A) _⦋0⦌}
  (M : ModulePointModel F P (ordinaryAlgebras.obj A) E)
  (ML : LargeProjectiveModuleLift UL (ordinaryEnvelope F N A) M.replacement.module)
  (G : GeometricModuliPoint O L J C D B SB UL T F P A Q FB SA R V M ML Y I Z)

/-- Its actual source-Hom comparison is a quasi-isomorphism between the same projective modules. -/
public theorem native_point_module_pre_hom_quasi_isomorphism :
  QuasiIso (pointModulePreHomLeg O L J C D B SB UL T F P A Q FB SA R V M ML Y I Z G) :=
  quasiIso_eHomWhiskerRight_of_isIso_homOf _ _
    (isIso_homOf_homEquivDGCycles ML.module.property (Z.functor.obj G.index).property
      G.comparison G.weak) _

end WantedExt.AlgebraicGeometry.ProperGeometricModuliRHomWanted
