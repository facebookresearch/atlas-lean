/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.SimplicialDeRhamMap

/-! # Tests for the map of simplicial de Rham models -/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamMap

universe u

variable {k : Type u} [CommRing k] {A B : SAlg k}
    (M : SimplicialDRModel A) (N : SimplicialDRModel B) (f : A ⟶ B)

-- In degree zero there are no differential factors, just a coefficient.
example (n : SimplexCategoryᵒᵖ) (a : A.obj n) :
    ((M.termIso 0 n).inv ≫ ((simplicial_deRham_map k A B M N f).map 0).app n ≫
      (N.termIso 0 n).hom) (formGenerator A 0 n (fun _ ↦ a)) =
      formGenerator B 0 n (fun _ ↦ f.app n a) :=
  (simplicial_deRham_map k A B M N f).generator 0 n _

-- Identity maps act as the identity on all forms, not just on generators.
example (p : ℕ) : (simplicial_deRham_map k A A M M (𝟙 A)).map p = 𝟙 (M.forms p) := by
  apply NatTrans.ext
  funext n
  apply forms_ext M
  intro b
  apply (M.termIso p n).toLinearEquiv.injective
  exact ((simplicial_deRham_map k A A M M (𝟙 A)).generator p n b).trans
    ((M.termIso p n).toLinearEquiv.apply_symm_apply _).symm

#print axioms simplicial_deRham_map
