/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.InitialNerveHornPairs.Triangle

open CategoryTheory SSet
open MathlibExt.AlgebraicTopology.CategoricalCocartesianSections
open scoped Simplicial

-- Cancellation in the triangle obtained by repeating the target of a cocartesian edge.
example {C : Type} [Category.{0} C] {E : SSet.{1}}
    (p : E ⟶ SSet.uliftFunctor.{1}.obj (nerve C)) [InnerFibration p]
    (e : E _⦋1⦌) (h : IsCocartesianEdge p e) :
    IsCocartesianEdge p (E.δ 0 (E.σ 1 e)) := by
  have hc := isCocartesianEdge_cancel p (SSet.yonedaEquiv.symm (E.σ 1 e))
  simp only [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply] at hc
  apply hc
  · exact (show E.δ 2 (E.σ 1 e) = e from
      ConcreteCategory.congr_hom (E.δ_comp_σ_succ (i := (1 : Fin 2))) e).symm ▸ h
  · exact (show E.δ 1 (E.σ 1 e) = e from
      ConcreteCategory.congr_hom (E.δ_comp_σ_self (i := (1 : Fin 2))) e).symm ▸ h
