/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Sites.IsSheafFor

/-!
# Descent on the image of a presieve

For an arbitrary functor `F : C ⥤ D`, a presieve `R` on `X`, and a Type-valued presheaf `P`
on `D`, the implication is
`R.IsSheafFor (F.op ⋙ P) → (R.map F).IsSheafFor P`.
The unique amalgamation in both statements is a section of `P` at `F.obj X`.
This direction needs no pullbacks or preservation of pullbacks.
-/

@[expose] public section

namespace CategoryTheory

universe v₁ v₂ u₁ u₂ w

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

/-- For `F : C ⥤ D`, a presieve `R` on `X : C` and `P : Dᵒᵖ ⥤ Type w`,
`R.IsSheafFor (F.op ⋙ P)` implies `(R.map F).IsSheafFor P`: every compatible family for
`R.map F` and `P` has a unique amalgamation in `P.obj (op (F.obj X))`. No pullbacks or
preservation of pullbacks are assumed; the converse implication is not asserted. -/
theorem Presieve.IsSheafFor.map_of_comp
    (F : C ⥤ D) {X : C} {R : Presieve X} {P : Dᵒᵖ ⥤ Type w}
    (hR : R.IsSheafFor (F.op ⋙ P)) :
    (R.map F).IsSheafFor P := by
  intro x hx
  let x' : R.FamilyOfElements (F.op ⋙ P) :=
    fun _ f hf ↦ x (F.map f) (.of hf)
  have hx' : x'.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
    exact hx (F.map g₁) (F.map g₂) (.of hf₁) (.of hf₂) (by
      simpa only [← F.map_comp] using congrArg F.map hcomm)
  obtain ⟨t, ht, ht_unique⟩ := hR x' hx'
  refine ⟨t, ?_, ?_⟩
  · intro Y f hf
    obtain ⟨hf⟩ := hf
    exact ht _ hf
  · intro t' ht'
    apply ht_unique
    intro Y f hf
    exact ht' (F.map f) (.of hf)

end CategoryTheory
