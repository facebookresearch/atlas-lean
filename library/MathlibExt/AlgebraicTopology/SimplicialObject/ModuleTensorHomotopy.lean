/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

-- Native tensor transport of simplicial module homotopies.
module

public import MathlibExt.AlgebraicTopology.SimplicialObject.HomotopyBifunctor
public import MathlibExt.Algebra.Category.ModuleCat.TensorBifunctor

/-!
# Native tensor of a simplicial module homotopy with a varying module

These constructions specialize the native bifunctor homotopy transport to
`ModuleCat.tensorBifunctorAt`. Their endpoint maps use Mathlib's existing
`Functor.whiskeringRight₂`. Their components are the actual native linear
tensor maps, with the degeneracy of the other varying simplicial module.
The ring universe and both module carrier universes are independent.

The component equations use the actual native linear tensor maps.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory SimplexCategory Opposite
open scoped Simplicial TensorProduct CategoryTheory.Prod

namespace CategoryTheory.SimplicialObject.Homotopy

variable {R : Type u} [CommRing R]

section TensorRight

variable {X Y : SimplicialObject (ModuleCat.{v} R)} {f g : X ⟶ Y}

/-- Tensor a native homotopy in the first factor with a varying second factor. -/
def moduleTensorRight (H : Homotopy f g) (Z : SimplicialObject (ModuleCat.{w} R)) :
    Homotopy
      ((((Functor.whiskeringRight₂ SimplexCategoryᵒᵖ _ _ _).obj
        (ModuleCat.tensorBifunctorAt.{u, v, w} R)).map f).app Z)
      ((((Functor.whiskeringRight₂ SimplexCategoryᵒᵖ _ _ _).obj
        (ModuleCat.tensorBifunctorAt.{u, v, w} R)).map g).app Z) :=
  H.whiskerBifunctorLeft (ModuleCat.tensorBifunctorAt.{u, v, w} R) Z

/-- The linear map underlying the `i`-th component of `H.moduleTensorRight Z` is the tensor
product of `H.h i` with the degeneracy `Z.σ i`. -/
@[simp]
theorem moduleTensorRight_h (H : Homotopy f g) (Z : SimplicialObject (ModuleCat.{w} R))
    {n : ℕ} (i : Fin (n + 1)) :
    ((H.moduleTensorRight Z).h i).hom =
      TensorProduct.map (H.h i).hom (Z.σ i).hom := by
  change ((Functor.uncurry.obj (ModuleCat.tensorBifunctorAt.{u, v, w} R)).map
    (H.h i ×ₘ (Z.σ i ≫ 𝟙 _))).hom = _
  rw [Category.comp_id, ModuleCat.tensorBifunctorAt_uncurry_map]
  rfl

/-- A pure tensor follows the original homotopy and the second-factor degeneracy. -/
theorem moduleTensorRight_h_tmul (H : Homotopy f g)
    (Z : SimplicialObject (ModuleCat.{w} R)) {n : ℕ} (i : Fin (n + 1))
    (x : X _⦋n⦌) (z : Z _⦋n⦌) :
    ((H.moduleTensorRight Z).h i).hom (x ⊗ₜ[R] z) =
      (H.h i).hom x ⊗ₜ[R] (Z.σ i).hom z := by
  rw [moduleTensorRight_h]
  exact TensorProduct.map_tmul _ _ _ _

end TensorRight

section TensorLeft

variable {X Y : SimplicialObject (ModuleCat.{w} R)} {f g : X ⟶ Y}

/-- Tensor a native homotopy in the second factor with a varying first factor. -/
def moduleTensorLeft (H : Homotopy f g) (Z : SimplicialObject (ModuleCat.{v} R)) :
    Homotopy
      ((((Functor.whiskeringRight₂ SimplexCategoryᵒᵖ _ _ _).obj
        (ModuleCat.tensorBifunctorAt.{u, v, w} R)).obj Z).map f)
      ((((Functor.whiskeringRight₂ SimplexCategoryᵒᵖ _ _ _).obj
        (ModuleCat.tensorBifunctorAt.{u, v, w} R)).obj Z).map g) :=
  H.whiskerBifunctorRight (ModuleCat.tensorBifunctorAt.{u, v, w} R) Z

/-- The linear map underlying the `i`-th component of `H.moduleTensorLeft Z` is the tensor
product of the degeneracy `Z.σ i` with `H.h i`. -/
@[simp]
theorem moduleTensorLeft_h (H : Homotopy f g) (Z : SimplicialObject (ModuleCat.{v} R))
    {n : ℕ} (i : Fin (n + 1)) :
    ((H.moduleTensorLeft Z).h i).hom =
      TensorProduct.map (Z.σ i).hom (H.h i).hom := by
  change ((Functor.uncurry.obj (ModuleCat.tensorBifunctorAt.{u, v, w} R)).map
    ((Z.σ i ≫ 𝟙 _) ×ₘ H.h i)).hom = _
  rw [Category.comp_id, ModuleCat.tensorBifunctorAt_uncurry_map]
  rfl

/-- A pure tensor follows the first-factor degeneracy and the original homotopy. -/
theorem moduleTensorLeft_h_tmul (H : Homotopy f g)
    (Z : SimplicialObject (ModuleCat.{v} R)) {n : ℕ} (i : Fin (n + 1))
    (z : Z _⦋n⦌) (x : X _⦋n⦌) :
    ((H.moduleTensorLeft Z).h i).hom (z ⊗ₜ[R] x) =
      (Z.σ i).hom z ⊗ₜ[R] (H.h i).hom x := by
  rw [moduleTensorLeft_h]
  exact TensorProduct.map_tmul _ _ _ _

end TensorLeft

end CategoryTheory.SimplicialObject.Homotopy
