/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SimplicialKanPathModel
import MathlibExt.CategoryTheory.DGSourceMore.SimplicialGroupKan

/-!
# Testing the endpoints of a nonconstant simplicial path

In the simplicial abelian group of integer labels on vertices, the constructed model evaluates
the edge labelled `(0, 1)` to `0` at its first endpoint and `1` at its second. Uncurrying the
model's constant-path inclusion gives the second projection `Δ[1] ⊗ Y → Y`.
-/

noncomputable section

open CategoryTheory Simplicial MonoidalClosed CartesianMonoidalCategory

private def labels : SimplicialObject AddCommGrpCat where
  obj d := AddCommGrpCat.of (Fin (d.unop.len + 1) → ℤ)
  map f := AddCommGrpCat.ofHom { toFun := fun v => v ∘ f.unop, map_zero' := rfl,
                                  map_add' := fun _ _ => rfl }

private abbrev Y := labels ⋙ forget AddCommGrpCat

private def edge : (Δ[1] : SSet) ⟶ Y := SSet.yonedaEquiv.symm (fun i => (i.val : ℤ))

private def path : Δ[0] ⟶ (simplicial_kan_path_model Y).P := curry (fst _ _ ≫ edge)

example : SSet.yonedaEquiv (path ≫ (simplicial_kan_path_model Y).p₀) 0 = 0 ∧
    SSet.yonedaEquiv (path ≫ (simplicial_kan_path_model Y).p₁) 0 = 1 := by
  exact ⟨rfl, rfl⟩

example : MonoidalClosed.uncurry (simplicial_kan_path_model Y).ι = snd Δ[1] Y :=
  uncurry_curry _
