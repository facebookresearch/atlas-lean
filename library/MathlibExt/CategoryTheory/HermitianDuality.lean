/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Opposites

/-!
# Hermitian objects and specified adjoints

In an arbitrary category `C`, fix a contravariant functor `D : Cᵒᵖ ⥤ C` and
a natural map `δ : 𝟭 C ⟶ D.rightOp ⋙ D`. A Hermitian object has a form
`h : X ⟶ D.obj (op X)` satisfying `δ.app X ≫ D.map h.op = h`.
An adjointable morphism carries maps `f : X ⟶ Y` and `a : Y ⟶ X` with
`a ≫ hX = hY ≫ D.map f.op`. Symmetry derives the reverse pairing equation,
so swapping these two maps gives an involutive contravariant functor.

The category and the dagger use only the natural bidual map `δ`; neither its
invertibility nor nondegeneracy of the forms is assumed. Monicity of a source form
suffices for uniqueness of an adjoint. The dagger anti-equivalence in
`MathlibExt.CategoryTheory.HermitianDuality.Equivalence` applies Atlas's
`Functor.IsInvolutiveDual` interface to the pair-swapping functor.
-/

@[expose] public section

open Opposite

universe v u

namespace CategoryTheory.HermitianDuality

variable {C : Type u} [Category.{v} C]

variable (D : Cᵒᵖ ⥤ C) (δ : 𝟭 C ⟶ D.rightOp ⋙ D)

/-- For a category `C`, functor `D : Cᵒᵖ ⥤ C` and natural map
`δ : 𝟭 C ⟶ D.rightOp ⋙ D`, a Hermitian object has a form
`h : X ⟶ D.obj (op X)` satisfying `δ.app X ≫ D.map h.op = h`.
The form and the bidual map need not be invertible or monic. -/
structure HermitianObject where
  /-- The underlying object. -/
  obj : C
  /-- The pairing as a morphism into the dual. -/
  form : obj ⟶ D.obj (op obj)
  /-- The symmetry equation `δ.app obj ≫ D.map form.op = form`. -/
  symmetric : δ.app obj ≫ D.map form.op = form

namespace HermitianObject

variable {D δ}

/-- For Hermitian objects `X`, `Y`, a morphism specifies both
`f : X.obj ⟶ Y.obj` and `a : Y.obj ⟶ X.obj`, with
`a ≫ X.form = Y.form ≫ D.map f.op`. -/
structure Hom (X Y : HermitianObject D δ) where
  /-- The forward map. -/
  hom : X.obj ⟶ Y.obj
  /-- The specified adjoint. -/
  adjoint : Y.obj ⟶ X.obj
  /-- The equation `adjoint ≫ X.form = Y.form ≫ D.map hom.op`. -/
  relation : adjoint ≫ X.form = Y.form ≫ D.map hom.op

namespace Hom

variable {X Y Z : HermitianObject D δ}

/-- Equal forward maps and equal specified adjoints imply equality of the pairs. -/
@[ext]
theorem ext {f g : Hom X Y} (forward : f.hom = g.hom)
    (backward : f.adjoint = g.adjoint) : f = g := by
  cases f
  cases g
  cases forward
  cases backward
  rfl

/-- For every adjointable pair `f : X ⟶ Y`, the reverse pairing equation
`f.hom ≫ Y.form = X.form ≫ D.map f.adjoint.op` holds. -/
theorem reverse_relation (f : Hom X Y) :
    f.hom ≫ Y.form = X.form ≫ D.map f.adjoint.op := by
  have hn : δ.app X.obj ≫ D.map (D.map f.hom.op).op = f.hom ≫ δ.app Y.obj :=
    (δ.naturality f.hom).symm
  have transposed := congrArg (fun k => D.map k.op) f.relation
  simp only [op_comp, D.map_comp] at transposed
  calc
    f.hom ≫ Y.form = f.hom ≫ δ.app Y.obj ≫ D.map Y.form.op := by
      rw [Y.symmetric]
    _ = δ.app X.obj ≫ (D.map (D.map f.hom.op).op ≫ D.map Y.form.op) := by
      rw [← Category.assoc, ← hn, Category.assoc]
    _ = δ.app X.obj ≫ (D.map X.form.op ≫ D.map f.adjoint.op) :=
      congrArg (fun k => δ.app X.obj ≫ k) transposed.symm
    _ = X.form ≫ D.map f.adjoint.op := by
      rw [← Category.assoc, X.symmetric]

/-- The identity pair has both maps equal to `𝟙 X.obj`. -/
def id (X : HermitianObject D δ) : Hom X X where
  hom := 𝟙 X.obj
  adjoint := 𝟙 X.obj
  relation := by simp only [Category.id_comp, op_id, D.map_id, Category.comp_id]

/-- The composite has forward map `f.hom ≫ g.hom` and adjoint `g.adjoint ≫ f.adjoint`. -/
def comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  hom := f.hom ≫ g.hom
  adjoint := g.adjoint ≫ f.adjoint
  relation := by
    calc
      (g.adjoint ≫ f.adjoint) ≫ X.form =
          g.adjoint ≫ (Y.form ≫ D.map f.hom.op) := by
        rw [Category.assoc, f.relation]
      _ = (g.adjoint ≫ Y.form) ≫ D.map f.hom.op := by
        rw [Category.assoc]
      _ = (Z.form ≫ D.map g.hom.op) ≫ D.map f.hom.op := by
        rw [g.relation]
      _ = Z.form ≫ D.map (f.hom ≫ g.hom).op := by
        rw [op_comp, D.map_comp, Category.assoc]

/-- If `X.form` is monic and both `a ≫ X.form` and `b ≫ X.form` equal
`Y.form ≫ D.map f.op`, then `a = b`. -/
theorem adjoint_unique [Mono X.form] (f : X.obj ⟶ Y.obj)
    (a b : Y.obj ⟶ X.obj)
    (ha : a ≫ X.form = Y.form ≫ D.map f.op)
    (hb : b ≫ X.form = Y.form ≫ D.map f.op) : a = b :=
  (cancel_mono X.form).1 (ha.trans hb.symm)

/-- If `X.form` is monic, equality `f.hom = g.hom` implies equality `f = g` of the pairs. -/
theorem ext_of_hom [Mono X.form] {f g : Hom X Y}
    (forward : f.hom = g.hom) : f = g := by
  apply ext forward
  apply (cancel_mono X.form).1
  rw [f.relation, g.relation, forward]

end Hom

/-- For a category `C`, `D : Cᵒᵖ ⥤ C` and natural `δ : 𝟭 C ⟶ D.rightOp ⋙ D`,
Hermitian objects form a category of pairs `(f, a)` satisfying
`a ≫ X.form = Y.form ≫ D.map f.op`. The identity is `(𝟙 X.obj, 𝟙 X.obj)`;
composition is `(f.hom ≫ g.hom, g.adjoint ≫ f.adjoint)`. These operations obey
`𝟙 X ≫ f = f`, `f ≫ 𝟙 Y = f`, and `(f ≫ g) ≫ h = f ≫ (g ≫ h)`.
Neither form monicity nor bidual invertibility is assumed. -/
instance : Category (HermitianObject D δ) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext (Category.id_comp f.hom) (Category.comp_id f.adjoint)
  comp_id f := Hom.ext (Category.comp_id f.hom) (Category.id_comp f.adjoint)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)
    (Category.assoc h.adjoint g.adjoint f.adjoint).symm

/-- For Hermitian objects `X` and `Y` in a category with contravariant functor `D` and
natural bidual map `δ`, equal forward maps and equal adjoints imply equality of categorical
morphisms `f g : X ⟶ Y`. No monicity or invertibility is assumed. -/
@[ext]
theorem hom_ext {X Y : HermitianObject D δ} {f g : X ⟶ Y}
    (forward : f.hom = g.hom) (backward : f.adjoint = g.adjoint) : f = g :=
  Hom.ext forward backward

namespace Hom

variable {X Y Z : HermitianObject D δ}

/-- For `f : X ⟶ Y`, the dagger `f.dagger : Y ⟶ X` has forward map `f.adjoint` and specified
adjoint `f.hom`; its pairing equation is `f.hom ≫ Y.form = X.form ≫ D.map f.adjoint.op`. -/
def dagger (f : X ⟶ Y) : Y ⟶ X where
  hom := f.adjoint
  adjoint := f.hom
  relation := f.reverse_relation

/-- For an adjointable pair `f`, `f.dagger.dagger = f`. -/
@[simp]
theorem dagger_dagger (f : X ⟶ Y) : f.dagger.dagger = f :=
  ext rfl rfl

/-- The dagger of the identity pair is the identity pair. -/
@[simp]
theorem dagger_id (X : HermitianObject D δ) : (𝟙 X : X ⟶ X).dagger = 𝟙 X :=
  ext rfl rfl

/-- The dagger obeys `(f ≫ g).dagger = g.dagger ≫ f.dagger`. -/
@[simp]
theorem dagger_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).dagger = g.dagger ≫ f.dagger :=
  ext rfl rfl

/-- The forward map of `𝟙 X` is `𝟙 X.obj`. -/
@[simp] theorem id_hom (X : HermitianObject D δ) : (𝟙 X : X ⟶ X).hom = 𝟙 X.obj := rfl

/-- The specified adjoint of `𝟙 X` is `𝟙 X.obj`. -/
@[simp] theorem id_adjoint (X : HermitianObject D δ) :
    (𝟙 X : X ⟶ X).adjoint = 𝟙 X.obj := rfl

/-- The forward map of `f ≫ g` is `f.hom ≫ g.hom`. -/
@[simp] theorem comp_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- The specified adjoint of `f ≫ g` is `g.adjoint ≫ f.adjoint`. -/
@[simp] theorem comp_adjoint (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).adjoint = g.adjoint ≫ f.adjoint := rfl

/-- The forward map of `f.dagger` is `f.adjoint`. -/
@[simp] theorem dagger_hom (f : X ⟶ Y) : f.dagger.hom = f.adjoint := rfl

/-- The specified adjoint of `f.dagger` is `f.hom`. -/
@[simp] theorem dagger_adjoint (f : X ⟶ Y) : f.dagger.adjoint = f.hom := rfl

end Hom

variable (D δ)

/-- For `D : Cᵒᵖ ⥤ C` and natural `δ : 𝟭 C ⟶ D.rightOp ⋙ D`, the functor
`HermitianObject D δ ⥤ C` sends `X` to `X.obj` and an adjointable pair `f` to `f.hom`.
It sends identities to identities and composites to composites. No form monicity or
invertibility of `δ` is assumed. -/
@[simps]
def forget : HermitianObject D δ ⥤ C where
  obj X := X.obj
  map f := f.hom

/-- For `D : Cᵒᵖ ⥤ C` and natural `δ : 𝟭 C ⟶ D.rightOp ⋙ D`, the functor
`(HermitianObject D δ)ᵒᵖ ⥤ HermitianObject D δ` sends `op X` to `X` and `f.op` to
`f.dagger`, whose forward map is `f.adjoint` and whose adjoint is `f.hom`.
It sends identity arrows to identities, and sends `(f ≫ g).op` to `g.dagger ≫ f.dagger`.
No form monicity or invertibility of `δ` is assumed. -/
@[simps]
def daggerFunctor : (HermitianObject D δ)ᵒᵖ ⥤ HermitianObject D δ where
  obj X := unop X
  map f := Hom.dagger f.unop
  map_id X := Hom.dagger_id (unop X)
  map_comp f g := Hom.dagger_comp g.unop f.unop

end HermitianObject

end CategoryTheory.HermitianDuality
