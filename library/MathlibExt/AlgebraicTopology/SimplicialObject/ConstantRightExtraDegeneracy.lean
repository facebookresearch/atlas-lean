/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.AlgebraicTopology.SimplicialObject.AugmentedRightExtraDegeneracy

/-!
# Constant simplicial augmentations and right extra degeneracies

For an object `P` of any category, the constant augmented simplicial object has identity right
extra-degeneracy maps. Every augmented simplicial object has its augmentation morphism to the
constant object on its target.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology

universe u v

namespace CategoryTheory.SimplicialObject.Augmented

variable {C : Type u} [Category.{v} C]

/-- The right extra degeneracy of a constant augmented simplicial object.

For any category object `P`, use identity maps for the augmentation section and each extra
degeneracy of its constant augmented simplicial object. -/
def constantRightExtraDegeneracy (P : C) :
    RightExtraDegeneracy ((SimplicialObject.Augmented.const (C := C)).obj P) where
  s' := 𝟙 P
  s _ := 𝟙 P
  s'_comp_ε := by change (𝟙 P) ≫ (𝟙 P) = 𝟙 P; exact Category.id_comp _
  s₀_comp_δ₀ := by change (𝟙 P) ≫ (𝟙 P) = (𝟙 P) ≫ (𝟙 P); rfl
  s_comp_δ_last n := by change (𝟙 P) ≫ (𝟙 P) = 𝟙 P; exact Category.id_comp _
  s_comp_δ n i := by change (𝟙 P) ≫ (𝟙 P) = (𝟙 P) ≫ (𝟙 P); rfl
  s_comp_σ n i := by change (𝟙 P) ≫ (𝟙 P) = (𝟙 P) ≫ (𝟙 P); rfl

/-- The augmentation morphism to a constant simplicial target.

An augmented simplicial object maps to the constant augmented object on its augmentation
point, using its augmentation as the simplicial map and the identity at the point. -/
def augmentationToConstant (X : SimplicialObject.Augmented C) :
    X ⟶ (SimplicialObject.Augmented.const (C := C)).obj X.right where
  left := X.hom
  right := 𝟙 X.right
  w := by
    dsimp only [SimplicialObject.Augmented.const]
    change X.hom ≫ 𝟙 ((SimplicialObject.const C).obj X.right) =
      X.hom ≫ (SimplicialObject.const C).map (𝟙 X.right)
    exact congrArg (fun f => X.hom ≫ f) ((SimplicialObject.const C).map_id X.right).symm

end CategoryTheory.SimplicialObject.Augmented

end
