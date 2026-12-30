/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.EtaleHypercoverComparison

/-!
# Evaluation of fixed-amplitude sections at the augmentation
-/

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry GeneralArcCoverModels GeneralCoefficientHyperdescentModels
open GeneralEtaleCoherentFamilies GeneralEtaleCoefficientModels GeneralEtalePullbackCoherence
open MathlibExt.AlgebraicTopology.NativeInitialSectionModels
open MathlibExt.AlgebraicTopology.QuasicategoricalModels
open scoped Simplicial

variable (Λ : Type) [Ring Λ]
  [∀ Y : _root_.AlgebraicGeometry.Scheme.{0},
    HasSheafify Y.smallEtaleTopology (ModuleCat.{1} Λ)]
  (S : ∀ {Y Z : _root_.AlgebraicGeometry.Scheme.{0}} (f : Y ⟶ Z), EtalePullbackSource Λ f)
  (U : ∀ Y : _root_.AlgebraicGeometry.Scheme.{0},
    EtaleComplexesPullbackCoherence.EtaleBaseChangeUnitSource Y)
  (C : CoefficientPseudofunctorSource Λ S U) (D : DerivedCoefficientFamily Λ S U C)

variable {X : QcqsScheme} (H : SimplicialObject (Over X))

example (n : ℕ) :
    CategoricalWeakEquivalence (native_amplitude_hypercover_comparison Λ S U C D H n).initial.map :=
  (native_amplitude_hypercover_comparison Λ S U C D H n).initial.weak

example :
    (native_amplitude_hypercover_comparison Λ S U C D H 0).initial.map ≫
      pullback.fst (amplitudeProjection Λ S U C D 0) (SSet.const (schemeBaseVertex X) :
        Δ[0] ⟶ BaseSet) =
      sectionValue (amplitudeProjection Λ S U C D 0) (augmentedBase H) augmentationVertex :=
  (native_amplitude_hypercover_comparison Λ S U C D H 0).initial.normalization
