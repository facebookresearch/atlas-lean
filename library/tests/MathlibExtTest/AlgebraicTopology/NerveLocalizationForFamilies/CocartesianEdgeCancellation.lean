/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.NerveLocalizationForFamilies.CocartesianEdgeCancellation

open CategoryTheory SSet SSet.HomotopyCategory
open MathlibExt.AlgebraicTopology NerveLocalization CategoricalCocartesianSections
open scoped Simplicial

-- Factoring the same projected arrow yields a retraction of any vertical factor in reverse.
example {C : Type} [Category.{0} C] {E : SSet.{1}} [Quasicategory E]
    (p : E ⟶ SSet.uliftFunctor.{1}.obj (nerve C))
    {x y : E _⦋0⦌} (e : E.Edge x y) (he : IsCocartesianEdge p e.edge)
    (k l : mk y ⟶ mk y) (hk : (baseFunctor p).map k = 𝟙 _)
    (hl : (baseFunctor p).map l = 𝟙 _) (h : (homMk e ≫ l) ≫ k = homMk e) :
    l ≫ k = 𝟙 _ :=
  cancel_endomorphism p he _ (by rw [Functor.map_comp, hk, hl, Category.id_comp])
    ((Category.assoc _ _ _).symm.trans h)
