/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.InitialSectionLifting.RelativeHorn

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open MathlibExt.AlgebraicTopology.InitialSectionLifting
open scoped Simplicial

-- With a positive-dimensional parameter no new transport is used, even on a single edge.
example {C : Type} [Category.{0} C] {E : SSet.{0}} [Quasicategory E]
    (p : E ⟶ SSet.uliftFunctor.{0}.obj (nerve C)) [InnerFibration p]
    (q : Δ[1] ⟶ SSet.uliftFunctor.{0}.obj (nerve C))
    (a : Λ[1, 0].toSSet ⊗ Δ[1] ⟶ E) (b : Δ[1] ⊗ ∂Δ[1].toSSet ⟶ E)
    (ha : a ≫ p = fst _ _ ≫ Λ[1, 0].ι ≫ q) (hb : b ≫ p = fst _ _ ≫ q)
    (hab : Λ[1, 0].ι ▷ _ ≫ b = _ ◁ ∂Δ[1].ι ≫ a)
    (ha' : Horizontal p a) (hb' : Horizontal p b) :
    ∃ c : Δ[1] ⊗ Δ[1] ⟶ E, _ ◁ ∂Δ[1].ι ≫ c = b ∧ Horizontal p c := by
  obtain ⟨c, _, hc, _, h⟩ := fill_relative (m := 0) p q (by simp) a b ha hb hab ha' hb'
  exact ⟨c, hc, h⟩
