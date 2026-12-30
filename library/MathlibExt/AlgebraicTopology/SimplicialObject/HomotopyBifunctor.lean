/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

-- Simplicial homotopies through arbitrary varying bifunctors.
module

public import Mathlib.AlgebraicTopology.SimplicialObject.Homotopy
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Simplicial homotopies through a varying bifunctor

The product construction uses Mathlib's `SimplicialObject.Homotopy`,
`Functor.prod'`, and `NatTrans.prod'`. Its seven homotopy laws are proved
componentwise in the native product category. Native `Homotopy.whiskerRight`
then transports it through an arbitrary uncurried bifunctor.

The one-input constructions use the native pointwise bifunctor
`Functor.whiskeringRight₂`. The other input remains a simplicial object;
its degeneracy appears in the homotopy component. No additive, monoidal,
flatness, size, or cofibrancy hypothesis is part of this generic API.

The constructions retain the native combinatorial homotopy structures.
-/

@[expose] public section

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

open SimplexCategory Opposite
open scoped Simplicial CategoryTheory.Prod

namespace CategoryTheory.SimplicialObject.Homotopy

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  {X₁ Y₁ : SimplicialObject C} {X₂ Y₂ : SimplicialObject D}
  {f₁ g₁ : X₁ ⟶ Y₁} {f₂ g₂ : X₂ ⟶ Y₂}

/-- Pair two native simplicial homotopies along the same homotopy parameter. -/
def prod' (H₁ : Homotopy f₁ g₁) (H₂ : Homotopy f₂ g₂) :
    Homotopy (NatTrans.prod' f₁ f₂) (NatTrans.prod' g₁ g₂) where
  h i := H₁.h i ×ₘ H₂.h i
  h_zero_comp_δ_zero n :=
    CategoryTheory.Prod.hom_ext
      (H₁.h_zero_comp_δ_zero n) (H₂.h_zero_comp_δ_zero n)
  h_last_comp_δ_last n :=
    CategoryTheory.Prod.hom_ext
      (H₁.h_last_comp_δ_last n) (H₂.h_last_comp_δ_last n)
  h_succ_comp_δ_castSucc_of_lt i j hij :=
    CategoryTheory.Prod.hom_ext
      (H₁.h_succ_comp_δ_castSucc_of_lt i j hij)
      (H₂.h_succ_comp_δ_castSucc_of_lt i j hij)
  h_succ_comp_δ_castSucc_succ j :=
    CategoryTheory.Prod.hom_ext
      (H₁.h_succ_comp_δ_castSucc_succ j)
      (H₂.h_succ_comp_δ_castSucc_succ j)
  h_castSucc_comp_δ_succ_of_lt i j hji :=
    CategoryTheory.Prod.hom_ext
      (H₁.h_castSucc_comp_δ_succ_of_lt i j hji)
      (H₂.h_castSucc_comp_δ_succ_of_lt i j hji)
  h_comp_σ_castSucc_of_le i j hij :=
    CategoryTheory.Prod.hom_ext
      (H₁.h_comp_σ_castSucc_of_le i j hij)
      (H₂.h_comp_σ_castSucc_of_le i j hij)
  h_comp_σ_succ_of_lt i j hji :=
    CategoryTheory.Prod.hom_ext
      (H₁.h_comp_σ_succ_of_lt i j hji)
      (H₂.h_comp_σ_succ_of_lt i j hji)

/-- The `i`-th component of `H₁.prod' H₂` is the pair of the `i`-th components of `H₁` and
`H₂`. -/
@[simp]
theorem prod'_h (H₁ : Homotopy f₁ g₁) (H₂ : Homotopy f₂ g₂)
    {n : ℕ} (i : Fin (n + 1)) :
    (H₁.prod' H₂).h i = H₁.h i ×ₘ H₂.h i := rfl

/-- The product of two constant homotopies is the constant homotopy of the product map. -/
@[simp]
theorem prod'_refl (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    (refl f₁).prod' (refl f₂) = refl (NatTrans.prod' f₁ f₂) := by
  ext n i <;> rfl

/-- Products commute with native precomposition of simplicial homotopies. -/
theorem prod'_precomp (H₁ : Homotopy f₁ g₁) (H₂ : Homotopy f₂ g₂)
    {W₁ : SimplicialObject C} {W₂ : SimplicialObject D}
    (p₁ : W₁ ⟶ X₁) (p₂ : W₂ ⟶ X₂) :
    (H₁.precomp p₁).prod' (H₂.precomp p₂) =
      (H₁.prod' H₂).precomp (NatTrans.prod' p₁ p₂) := by
  ext n i <;> rfl

/-- Products commute with native postcomposition of simplicial homotopies. -/
theorem prod'_postcomp (H₁ : Homotopy f₁ g₁) (H₂ : Homotopy f₂ g₂)
    {Z₁ : SimplicialObject C} {Z₂ : SimplicialObject D}
    (q₁ : Y₁ ⟶ Z₁) (q₂ : Y₂ ⟶ Z₂) :
    (H₁.postcomp q₁).prod' (H₂.postcomp q₂) =
      (H₁.prod' H₂).postcomp (NatTrans.prod' q₁ q₂) := by
  ext n i <;> rfl

/-- Transport paired native homotopies through an arbitrary bifunctor.
The source object is `(X₁.prod' X₂) ⋙ Functor.uncurry.obj F`. -/
def whiskerBifunctor (H₁ : Homotopy f₁ g₁) (H₂ : Homotopy f₂ g₂)
    (F : C ⥤ D ⥤ E) :
    Homotopy
      (Functor.whiskerRight (NatTrans.prod' f₁ f₂) (Functor.uncurry.obj F))
      (Functor.whiskerRight (NatTrans.prod' g₁ g₂) (Functor.uncurry.obj F)) :=
  (H₁.prod' H₂).whiskerRight (Functor.uncurry.obj F)

/-- The `i`-th component of `H₁.whiskerBifunctor H₂ F` applies `F` to `H₁.h i` in the first
variable, then to `H₂.h i` in the second. -/
@[simp]
theorem whiskerBifunctor_h (H₁ : Homotopy f₁ g₁) (H₂ : Homotopy f₂ g₂)
    (F : C ⥤ D ⥤ E) {n : ℕ} (i : Fin (n + 1)) :
    (H₁.whiskerBifunctor H₂ F).h i =
      (F.map (H₁.h i)).app (X₂ _⦋n⦌) ≫
        (F.obj (Y₁ _⦋n + 1⦌)).map (H₂.h i) := rfl

/-- Native bifunctor naturality permits either order of the two component maps. -/
theorem whiskerBifunctor_h_eq (H₁ : Homotopy f₁ g₁) (H₂ : Homotopy f₂ g₂)
    (F : C ⥤ D ⥤ E) {n : ℕ} (i : Fin (n + 1)) :
    (H₁.whiskerBifunctor H₂ F).h i =
      (F.obj (X₁ _⦋n⦌)).map (H₂.h i) ≫
        (F.map (H₁.h i)).app (Y₂ _⦋n + 1⦌) := by
  rw [whiskerBifunctor_h]
  exact ((F.map (H₁.h i)).naturality (H₂.h i)).symm

/-- A homotopy in the first input, with a varying simplicial second input.
The endpoints are the maps of Mathlib's native pointwise bifunctor. -/
def whiskerBifunctorLeft (H₁ : Homotopy f₁ g₁) (F : C ⥤ D ⥤ E)
    (Z : SimplicialObject D) :
    Homotopy
      ((((Functor.whiskeringRight₂ SimplexCategoryᵒᵖ C D E).obj F).map f₁).app Z)
      ((((Functor.whiskeringRight₂ SimplexCategoryᵒᵖ C D E).obj F).map g₁).app Z) :=
  H₁.whiskerBifunctor (refl (𝟙 Z)) F

/-- A homotopy in the second input, with a varying simplicial first input.
The endpoints are the maps of Mathlib's native pointwise bifunctor. -/
def whiskerBifunctorRight (H₂ : Homotopy f₂ g₂) (F : C ⥤ D ⥤ E)
    (Z : SimplicialObject C) :
    Homotopy
      ((((Functor.whiskeringRight₂ SimplexCategoryᵒᵖ C D E).obj F).obj Z).map f₂)
      ((((Functor.whiskeringRight₂ SimplexCategoryᵒᵖ C D E).obj F).obj Z).map g₂) :=
  (refl (𝟙 Z)).whiskerBifunctor H₂ F

/-- The `i`-th component of `H₁.whiskerBifunctorLeft F Z` applies `F` to `H₁.h i` in the first
variable, then to the degeneracy `Z.σ i` in the second. -/
@[simp]
theorem whiskerBifunctorLeft_h (H₁ : Homotopy f₁ g₁) (F : C ⥤ D ⥤ E)
    (Z : SimplicialObject D) {n : ℕ} (i : Fin (n + 1)) :
    (H₁.whiskerBifunctorLeft F Z).h i =
      (F.map (H₁.h i)).app (Z _⦋n⦌) ≫
        (F.obj (Y₁ _⦋n + 1⦌)).map (Z.σ i) := by
  change (F.map (H₁.h i)).app _ ≫
    (F.obj _).map (Z.σ i ≫ 𝟙 _) = _
  rw [Category.comp_id]

/-- The `i`-th component of `H₂.whiskerBifunctorRight F Z` applies `F` to the degeneracy `Z.σ i`
in the first variable, then to `H₂.h i` in the second. -/
@[simp]
theorem whiskerBifunctorRight_h (H₂ : Homotopy f₂ g₂) (F : C ⥤ D ⥤ E)
    (Z : SimplicialObject C) {n : ℕ} (i : Fin (n + 1)) :
    (H₂.whiskerBifunctorRight F Z).h i =
      (F.map (Z.σ i)).app (X₂ _⦋n⦌) ≫
        (F.obj (Z _⦋n + 1⦌)).map (H₂.h i) := by
  change (F.map (Z.σ i ≫ 𝟙 _)).app _ ≫
    (F.obj _).map (H₂.h i) = _
  rw [Category.comp_id]

/-- Naturality in the second simplicial input is earned from its actual
degeneracy naturality. No homotopy-coherence witness is supplied. -/
theorem whiskerBifunctorLeft_h_naturality (H₁ : Homotopy f₁ g₁)
    (F : C ⥤ D ⥤ E) {Z Z' : SimplicialObject D} (t : Z ⟶ Z')
    {n : ℕ} (i : Fin (n + 1)) :
    (((((Functor.whiskeringRight₂ SimplexCategoryᵒᵖ C D E).obj F).obj X₁).map t).app
        (op ⦋n⦌)) ≫ (H₁.whiskerBifunctorLeft F Z').h i =
      (H₁.whiskerBifunctorLeft F Z).h i ≫
        (((((Functor.whiskeringRight₂ SimplexCategoryᵒᵖ C D E).obj F).obj Y₁).map t).app
          (op ⦋n + 1⦌)) := by
  let U : C × D ⥤ E := Functor.uncurry.obj F
  change U.map (𝟙 _ ×ₘ t.app (op ⦋n⦌)) ≫
      U.map (H₁.h i ×ₘ (Z'.σ i ≫ 𝟙 _)) =
    U.map (H₁.h i ×ₘ (Z.σ i ≫ 𝟙 _)) ≫
      U.map (𝟙 _ ×ₘ t.app (op ⦋n + 1⦌))
  rw [← U.map_comp, ← U.map_comp]
  apply congrArg U.map
  apply CategoryTheory.Prod.hom_ext
  · simp only [prod_comp_fst, Category.id_comp, Category.comp_id]
  · simpa only [prod_comp_snd, Category.comp_id] using (σ_naturality t i).symm

/-- Naturality in the first simplicial input is earned from its actual
degeneracy naturality. No homotopy-coherence witness is supplied. -/
theorem whiskerBifunctorRight_h_naturality (H₂ : Homotopy f₂ g₂)
    (F : C ⥤ D ⥤ E) {Z Z' : SimplicialObject C} (t : Z ⟶ Z')
    {n : ℕ} (i : Fin (n + 1)) :
    (((((Functor.whiskeringRight₂ SimplexCategoryᵒᵖ C D E).obj F).map t).app X₂).app
        (op ⦋n⦌)) ≫ (H₂.whiskerBifunctorRight F Z').h i =
      (H₂.whiskerBifunctorRight F Z).h i ≫
        (((((Functor.whiskeringRight₂ SimplexCategoryᵒᵖ C D E).obj F).map t).app Y₂).app
          (op ⦋n + 1⦌)) := by
  let U : C × D ⥤ E := Functor.uncurry.obj F
  change U.map (t.app (op ⦋n⦌) ×ₘ 𝟙 _) ≫
      U.map ((Z'.σ i ≫ 𝟙 _) ×ₘ H₂.h i) =
    U.map ((Z.σ i ≫ 𝟙 _) ×ₘ H₂.h i) ≫
      U.map (t.app (op ⦋n + 1⦌) ×ₘ 𝟙 _)
  rw [← U.map_comp, ← U.map_comp]
  apply congrArg U.map
  apply CategoryTheory.Prod.hom_ext
  · simpa only [prod_comp_fst, Category.comp_id] using (σ_naturality t i).symm
  · simp only [prod_comp_snd, Category.id_comp, Category.comp_id]

end CategoryTheory.SimplicialObject.Homotopy
