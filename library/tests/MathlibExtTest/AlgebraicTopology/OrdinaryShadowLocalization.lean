/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.OrdinaryShadowLocalization

/-!
# Ordinary localization at two universe levels
-/

open CategoryTheory Opposite
open MathlibExt.AlgebraicTopology.OrdinaryShadowLocalization
open MathlibExt.AlgebraicTopology.QuasicategoricalModels
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open scoped Simplicial

example {A : Type 2} [Category.{1} A] {E : SSet.{2}} (s : nerve A ⟶ E)
    (W : MorphismProperty A)
    (hi : ∀ (x y : A) (f : x ⟶ y), W f → IsEquivalenceEdge E
      (s.app (op ⦋1⦌) (nerve.edgeMk f).edge))
    (hu : ∀ (Z : SSet.{2}) [SSet.Quasicategory Z],
      ∃ f : mapping E Z ⟶ ((mapping (nerve A) Z).fullEnhancedSubcategory (inverting W Z)).toSSet,
        f ≫ SSet.Subcomplex.ι _ = precomposition s Z ∧ CategoricalWeakEquivalence f)
    {T : Type} [SmallCategory T] (G : A ⥤ T) (hG : W.IsInvertedBy G) :
    ∃ H : E.HomotopyCategory ⥤ T, Nonempty (edges s ⋙ H ≅ G) := by
  have := localization.{2, 1} s W hi hu
  exact ⟨Localization.lift G hG (edges s), ⟨Localization.fac G hG (edges s)⟩⟩
