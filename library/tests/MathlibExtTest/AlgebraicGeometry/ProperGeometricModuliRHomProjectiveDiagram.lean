/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomProjectiveDiagram

/-! # The augmentation on geometric modules and on homogeneous arrows -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.GeometricPerfectDGYonedaModels
open MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
open MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomModels
open WantedExt.AlgebraicGeometry.ProperGeometricModuliRHomWanted

universe u

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O) (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (C : ChartRestrictionSystem O) (D : ProperSpaceSituation.{u}) (B : AffineProperFamily D)
  (SB : ScalarLinearitySource B.ring (affineProperProjection D B)) (UL : CochainLiftModel B.ring)
  (T : SmallPerfectTestModel O L J C SB UL) (F : DGFrame B.ring (oppositeCategory T.category))
  {N : ShuffleAlgebraFunctor B.ring} (A : CommAlgCat.{u} B.ring)
  (Q : PullbackSystem.{u}) (FB : NativeFramePerfectTests O L J C D B SB UL T F)
  (SA : ScalarLinearitySource B.ring (baseCoefficientProjection D B A))
  (R : RawPullbackDGSource Q (coefficientSourceMap D B A) B.ring
    (affineProperProjection D B) (baseCoefficientProjection D B A) SB SA)
  (V : TestPullbackDGSource R (frameTestCategory UL F) FB.functor)
  (Y : GeometricEnvelopingYoneda O L J C D B SB UL T F (N := N) A Q FB SA R V)
  (I : CofibrantReplacement (qcohDGCategory O L J C SA))

local notation "Z" =>
  native_geometric_projective_module_diagram O L J C D B SB UL T F A Q FB SA R V Y I
local notation "k" => LargeScalar B.ring
local notation "raw" => cofibrantModulesToRaw (A := B.ring) (largeOrdinaryEnvelope UL F N A)

-- A component is a trivial fibration to the prescribed geometric module.
example (i : I.category) : IsModuleTrivialFibration
    ((DGFunctor.homEquivDGCycles k ((Z).functor.obj i).obj
      (Y.functor.obj (I.augmentation.obj i))).symm
      ⟨(Z).augmentation.dgApp i, (Z).augmentation.dgApp_mem_dgCycles i⟩) :=
  (Z).trivial i

-- Naturality applies to arrows of negative degree, not only closed degree-zero arrows.
example {i j : I.category} (a : DGHom k (-1) i j) :
    dgComp k (((Z).functor.comp (Cochains k) raw).dgMap (-1) a)
        ((Z).augmentation.dgApp j) (add_zero _) =
      dgComp k ((Z).augmentation.dgApp i)
        ((I.augmentation.comp (Cochains k) Y.functor).dgMap (-1) a) (zero_add _) :=
  (Z).augmentation.dgComp_dgMap_dgApp a
