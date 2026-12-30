/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.NativeValuationDiagramModels

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry NativeValuationDiagramModels GeneralArcCoverModels
open GeneralEtaleCoefficientModels GeneralEtaleCoherentFamilies GeneralEtalePullbackCoherence
open MathlibExt.AlgebraicTopology.NativeInitialSectionModels
open MathlibExt.AlgebraicTopology.QuasicategoricalModels
open scoped Simplicial

variable (Λ : Type) [Ring Λ]
  [∀ Y : Scheme.{0}, HasSheafify Y.smallEtaleTopology (ModuleCat.{1} Λ)]
  (S : ∀ {Y Z : Scheme.{0}} (f : Y ⟶ Z), EtalePullbackSource Λ f)
  (U : ∀ Y : Scheme.{0}, EtaleComplexesPullbackCoherence.EtaleBaseChangeUnitSource Y)
  (C : CoefficientPseudofunctorSource Λ S U) (D : DerivedCoefficientFamily Λ S U C)

example {J : Type} [Category.{0} J] {X : QcqsScheme} (H : J ⥤ Over X) :
    CategoricalWeakEquivalence (native_constructible_diagram_source Λ S U C D H).map :=
  (native_constructible_diagram_source Λ S U C D H).weak

example {X : QcqsScheme} (H : Discrete PEmpty.{1} ⥤ Over X) :
    (native_constructible_diagram_source Λ S U C D H).map ≫
      pullback.fst (constructibleProjection Λ S U C D)
        (SSet.const (baseVertex (augmentedCoefficientBase H) coefficientAugmentationVertex) :
          Δ[0] ⟶ BaseSet) =
    sectionValue (constructibleProjection Λ S U C D)
      (augmentedCoefficientBase H) coefficientAugmentationVertex :=
  (native_constructible_diagram_source Λ S U C D H).normalization
