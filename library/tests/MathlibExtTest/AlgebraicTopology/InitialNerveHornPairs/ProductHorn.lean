/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.InitialNerveHornPairs.ProductHorn

open CategoryTheory MonoidalCategory Opposite SSet
open MathlibExt.AlgebraicTopology.CategoricalCocartesianSections
open scoped Simplicial

-- With one parameter edge, the two horizontal edges belong to its endpoint boundary.
example {E B : SSet} (p : E ⟶ B) [InnerFibration p]
    (a : (Subcomplex.unionProd Λ[1, 0] ∂Δ[1]).toSSet ⟶ E)
    (q : Δ[1] ⊗ Δ[1] ⟶ B)
    (ha : a ≫ p = (Subcomplex.unionProd Λ[1, 0] ∂Δ[1]).ι ≫ q)
    (he : ∀ x, IsCocartesianEdge p (a.app (op ⦋1⦌) x)) :
    ∃ b : Δ[1] ⊗ Δ[1] ⟶ E,
      (Subcomplex.unionProd Λ[1, 0] ∂Δ[1]).ι ≫ b = a ∧ b ≫ p = q := by
  refine fill_product_horn (m := 0) p a q ha (fun r => ⟨?_, he _⟩)
  apply (Subcomplex.mem_unionProd_iff _ _ _).mpr
  left
  rw [mem_boundary_iff_notMem_range]
  refine ⟨1 - r, ?_⟩
  rintro ⟨i, hi⟩
  change r = 1 - r at hi
  fin_cases r <;> contradiction
