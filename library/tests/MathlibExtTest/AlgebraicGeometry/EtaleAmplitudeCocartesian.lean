/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.EtaleAmplitudeCocartesian

/-!
# Actual cocartesian lifts for complexes concentrated in degree zero
-/

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.GeneralCoefficientHyperdescentModels
open MathlibExt.AlgebraicGeometry.GeneralEtaleCoherentFamilies
open MathlibExt.AlgebraicGeometry.GeneralEtaleCoefficientModels
open MathlibExt.AlgebraicGeometry.GeneralEtalePullbackCoherence
open MathlibExt.AlgebraicTopology.CategoricalCocartesianSections
open scoped Simplicial

example (Λ : Type) [Ring Λ]
    [∀ Y : AlgebraicGeometry.Scheme.{0}, HasSheafify Y.smallEtaleTopology (ModuleCat.{1} Λ)]
    (S : ∀ {Y Z : AlgebraicGeometry.Scheme.{0}} (f : Y ⟶ Z), EtalePullbackSource Λ f)
    (U : ∀ Y : AlgebraicGeometry.Scheme.{0},
      MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence.EtaleBaseChangeUnitSource Y)
    (C : CoefficientPseudofunctorSource Λ S U) (D : DerivedCoefficientFamily Λ S U C)
    (b : BaseSet _⦋1⦌) (x : (amplitudeFamily Λ S U C D 0 0) _⦋0⦌)
    (h : (amplitudeProjection Λ S U C D 0).app (op ⦋0⦌) x = BaseSet.δ 1 b) :
    ∃ e : (amplitudeFamily Λ S U C D 0 0) _⦋1⦌,
      (amplitudeFamily Λ S U C D 0 0).δ 1 e = x ∧
      (amplitudeProjection Λ S U C D 0).app (op ⦋1⦌) e = b ∧
      IsCocartesianEdge (amplitudeProjection Λ S U C D 0) e :=
  (native_amplitude_cocartesian Λ S U C D 0).lift b x h
