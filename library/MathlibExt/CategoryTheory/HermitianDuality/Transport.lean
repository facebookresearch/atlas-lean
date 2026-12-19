/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.HermitianDuality

/-!
# Hermitian forms induced along morphisms

For `D : Cᵒᵖ ⥤ C` and natural `δ : 𝟭 C ⟶ D.rightOp ⋙ D`, a Hermitian form on `Y`
induces a Hermitian form along any `f : X ⟶ Y.obj` by `f ≫ Y.form ≫ D.map f.op`.
Along an isomorphism, the induced Hermitian object is isomorphic to `Y` by the
original ambient isomorphism and its inverse as the two components.
-/

@[expose] public section

open Opposite

universe v u

namespace CategoryTheory.HermitianDuality.HermitianObject

variable {C : Type u} [Category.{v} C]
  {D : Cᵒᵖ ⥤ C} {δ : 𝟭 C ⟶ D.rightOp ⋙ D}

/-- For `D : Cᵒᵖ ⥤ C`, natural `δ`, and Hermitian `Y`, the form induced along
`f : X ⟶ Y.obj` has underlying object `X` and form `f ≫ Y.form ≫ D.map f.op`.
It satisfies `δ.app X ≫ D.map (f ≫ Y.form ≫ D.map f.op).op = f ≫ Y.form ≫ D.map f.op`.
No invertibility or monicity of `f`, `Y.form`, or `δ` is assumed. -/
@[simps obj form]
def induced {X : C} (Y : HermitianObject D δ) (f : X ⟶ Y.obj) :
    HermitianObject D δ where
  obj := X
  form := f ≫ Y.form ≫ D.map f.op
  symmetric := by
    have hn : δ.app X ≫ D.map (D.map f.op).op = f ≫ δ.app Y.obj :=
      (δ.naturality f).symm
    calc
      δ.app X ≫ D.map (f ≫ Y.form ≫ D.map f.op).op =
          (δ.app X ≫ D.map (D.map f.op).op) ≫ D.map Y.form.op ≫ D.map f.op := by
        simp only [op_comp, D.map_comp, Category.assoc]
      _ = (f ≫ δ.app Y.obj) ≫ D.map Y.form.op ≫ D.map f.op := by
        rw [hn]
      _ = f ≫ (δ.app Y.obj ≫ D.map Y.form.op) ≫ D.map f.op := by
        simp only [Category.assoc]
      _ = f ≫ Y.form ≫ D.map f.op := by rw [Y.symmetric]

/-- The induced form obeys `induced Y (𝟙 Y.obj) = Y`. -/
@[simp]
theorem induced_id (Y : HermitianObject D δ) : induced Y (𝟙 Y.obj) = Y := by
  cases Y
  simp [induced]

/-- For `f : X ⟶ Y.obj` and `g : A ⟶ X`, the induced forms obey
`induced (induced Y f) g = induced Y (g ≫ f)`. -/
theorem induced_comp {A X : C} (Y : HermitianObject D δ)
    (f : X ⟶ Y.obj) (g : A ⟶ X) :
    induced (induced Y f) g = induced Y (g ≫ f) := by
  dsimp [induced]
  congr 1
  simp only [D.map_comp, Category.assoc]

/-- An ambient isomorphism `e : X ≅ Y.obj` gives `induced Y e.hom ≅ Y`.
Its forward pair has maps `(e.hom, e.inv)` and its inverse pair has maps `(e.inv, e.hom)`.
The construction requires only the given functor `D`, natural `δ` and Hermitian form of `Y`. -/
@[simps! hom_hom hom_adjoint inv_hom inv_adjoint]
def inducedIso {X : C} (Y : HermitianObject D δ) (e : X ≅ Y.obj) :
    induced Y e.hom ≅ Y := by
  let f : induced Y e.hom ⟶ Y :=
    { hom := e.hom
      adjoint := e.inv
      relation := by
        change e.inv ≫ (e.hom ≫ Y.form ≫ D.map e.hom.op) = Y.form ≫ D.map e.hom.op
        simp only [e.inv_hom_id_assoc] }
  exact
    { hom := f
      inv := f.dagger
      hom_inv_id := Hom.ext e.hom_inv_id e.hom_inv_id
      inv_hom_id := Hom.ext e.inv_hom_id e.inv_hom_id }

end CategoryTheory.HermitianDuality.HermitianObject
