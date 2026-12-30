/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.NerveLocalizationForFamilies.Comparison
import MathlibExt.AlgebraicGeometry.GeneralEtaleCoherentFamilies

open CategoryTheory AlgebraicGeometry SSet Opposite
open MathlibExt.AlgebraicTopology NerveLocalization QuasicategoricalModels
open MathlibExt.AlgebraicGeometry GeneralEtaleCoefficientModels
open GeneralEtaleCoherentFamilies GeneralEtalePullbackCoherence
open scoped Simplicial

variable (Λ : Type) [Ring Λ]
  [∀ X : Scheme.{0}, HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ)]
  (S : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y), EtalePullbackSource Λ f)
  (U : ∀ X : Scheme.{0}, EtaleComplexesPullbackCoherence.EtaleBaseChangeUnitSource X)
  (C : CoefficientPseudofunctorSource Λ S U) (D : DerivedCoefficientFamily Λ S U C)

-- The native family gives the tests for the ordinary localization at the actual weak arrows.
example :
    let W : MorphismProperty (CoefficientFamilies Λ S U C) := fun _ _ f => IsFamilyWeak Λ S U C f
    ∃ F : W.Localization ⥤ D.total.HomotopyCategory,
      F.IsEquivalence ∧ W.Q ⋙ F = generators _ ⋙ mapHomotopyCategory D.source := by
  intro W
  let F := generators _ ⋙ mapHomotopyCategory D.source
  have h : W.IsInvertedBy F := fun x y f hf =>
    ((D.invert x y f hf).nonempty_invStruct (e := (nerve.edgeMk f).map D.source)).some.isEquivalence
  exact ⟨Localization.Construction.lift F h,
    localization_comparison.{2, 1} D.source W D.source_objects h (fun T _ => D.universal (nerve T)),
    Localization.Construction.fac F h⟩
