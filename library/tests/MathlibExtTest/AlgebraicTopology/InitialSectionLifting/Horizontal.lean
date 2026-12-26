/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.InitialSectionLifting.Horizontal

open CategoryTheory SSet MonoidalCategory
open MathlibExt.AlgebraicTopology CategoricalCocartesianSections InitialSectionLifting
open scoped Simplicial

-- In a triangle the first edge is already in the horn.
example {C : Type} [Category.{0} C] {E T : SSet.{0}} [Quasicategory E]
    (p : E ⟶ SSet.uliftFunctor.{0}.obj (nerve C)) [InnerFibration p]
    (a : Δ[2] ⊗ T ⟶ E) (h : Horizontal p (Λ[2, 0].ι ▷ T ≫ a)) :
    Horizontal p a := by
  apply horizontal_of_horn p a h
  intro r
  have hm : front.{0} 1 ∈ Λ[2, 0].obj _ := by
    rw [mem_horn_iff_notMem_range]
    refine ⟨2, by decide, ?_⟩
    rintro ⟨i, hi⟩
    fin_cases i <;> exact absurd hi (by decide)
  exact h r ⟨_, hm⟩
