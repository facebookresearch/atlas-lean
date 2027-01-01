/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Yoneda

/-!
# Free abelian representables

The native coyoneda functor followed by the native free abelian group functor
represents evaluation of abelian-group-valued diagrams. Its generator formula
gives explicit maps, their precomposition law, and projectivity from the
componentwise surjectivity of an epimorphism.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe u v

namespace CategoryTheory.FreeAbelianRepresentable

open CategoryTheory Limits Opposite

variable {C : Type u} [Category.{v} C]

/-- The native free abelian group on the arrows out of an object. -/
def obj (x : C) : C ⥤ AddCommGrpCat.{v} :=
  coyoneda.obj (op x) ⋙ AddCommGrpCat.free

/-- Free abelian representables vary contravariantly in their representing object. -/
def functor (C : Type u) [Category.{v} C] : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{v} :=
  coyoneda ⋙ (Functor.whiskeringRight C (Type v) AddCommGrpCat).obj AddCommGrpCat.free

/-- An arrow induces precomposition on the free abelian representables. -/
def map {x y : C} (f : x ⟶ y) : obj y ⟶ obj x :=
  (functor C).map f.op

@[simp]
theorem map_of {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    (map f).app z (FreeAbelianGroup.of g) = FreeAbelianGroup.of (f ≫ g) :=
  rfl

@[simp]
theorem map_id (x : C) : map (𝟙 x) = 𝟙 (obj x) :=
  (functor C).map_id (op x)

@[reassoc]
theorem map_comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    map g ≫ map f = map (f ≫ g) :=
  ((functor C).map_comp g.op f.op).symm

/-- The map determined by the image of the identity generator. -/
def desc (F : C ⥤ AddCommGrpCat.{v}) (x : C) (a : F.obj x) : obj x ⟶ F where
  app y := AddCommGrpCat.ofHom (FreeAbelianGroup.lift fun (f : x ⟶ y) => F.map f a)
  naturality y z g := by
    apply AddCommGrpCat.hom_ext
    apply FreeAbelianGroup.lift_ext
    intro f
    change FreeAbelianGroup.lift _
        (FreeAbelianGroup.map (fun (h : x ⟶ y) => h ≫ g) (FreeAbelianGroup.of f)) =
      F.map g (FreeAbelianGroup.lift _ (FreeAbelianGroup.of f))
    simp only [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of]
    exact ConcreteCategory.congr_hom (F.map_comp f g) a

@[simp]
theorem desc_of (F : C ⥤ AddCommGrpCat.{v}) (x y : C) (a : F.obj x) (f : x ⟶ y) :
    (desc F x a).app y (FreeAbelianGroup.of f) = F.map f a :=
  FreeAbelianGroup.lift_apply_of _ _

/-- Naturality determines the value on every generator from the identity generator. -/
theorem app_of {x : C} {F : C ⥤ AddCommGrpCat.{v}} (f : obj x ⟶ F)
    (y : C) (g : x ⟶ y) :
    f.app y (FreeAbelianGroup.of g) = F.map g (f.app x (FreeAbelianGroup.of (𝟙 x))) := by
  have h := ConcreteCategory.congr_hom (f.naturality g) (FreeAbelianGroup.of (𝟙 x))
  change f.app y
      (FreeAbelianGroup.map (fun (k : x ⟶ x) => k ≫ g) (FreeAbelianGroup.of (𝟙 x))) =
    F.map g (f.app x (FreeAbelianGroup.of (𝟙 x))) at h
  simpa only [FreeAbelianGroup.map_of_apply, Category.id_comp] using h

/-- Equality of the identity-generator images determines a map from a representable. -/
theorem hom_ext {x : C} {F : C ⥤ AddCommGrpCat.{v}} {f g : obj x ⟶ F}
    (h : f.app x (FreeAbelianGroup.of (𝟙 x)) =
      g.app x (FreeAbelianGroup.of (𝟙 x))) : f = g := by
  apply NatTrans.ext
  funext y
  apply AddCommGrpCat.hom_ext
  refine FreeAbelianGroup.lift_ext (f.app y).hom (g.app y).hom (fun (k : x ⟶ y) => ?_)
  change f.app y (FreeAbelianGroup.of k) = g.app y (FreeAbelianGroup.of k)
  rw [app_of f, app_of g, h]

/-- Maps from a free abelian representable are elements of the represented value. -/
def homEquiv (x : C) (F : C ⥤ AddCommGrpCat.{v}) : (obj x ⟶ F) ≃ F.obj x where
  toFun f := f.app x (FreeAbelianGroup.of (𝟙 x))
  invFun := desc F x
  left_inv f := by
    apply hom_ext
    simp only [desc_of, F.map_id, AddCommGrpCat.id_apply]
  right_inv a := by
    simp only [desc_of, F.map_id, AddCommGrpCat.id_apply]

/-- The representing equivalence is additive. -/
def homAddEquiv (x : C) (F : C ⥤ AddCommGrpCat.{v}) : (obj x ⟶ F) ≃+ F.obj x :=
  { homEquiv x F with map_add' := fun _ _ => rfl }

@[simp]
theorem homEquiv_comp {x : C} {F G : C ⥤ AddCommGrpCat.{v}}
    (f : obj x ⟶ F) (g : F ⟶ G) :
    homEquiv x G (f ≫ g) = g.app x (homEquiv x F f) :=
  rfl

/-- Precomposition corresponds to the actual diagram structure map. -/
theorem homEquiv_precomp {x y : C} {F : C ⥤ AddCommGrpCat.{v}}
    (u : x ⟶ y) (f : obj x ⟶ F) :
    homEquiv y F (map u ≫ f) = F.map u (homEquiv x F f) := by
  change f.app y ((map u).app y (FreeAbelianGroup.of (𝟙 y))) = _
  rw [map_of, Category.comp_id]
  exact app_of f y u

/-- Free abelian representables are projective in the actual functor category. -/
instance projective (x : C) : Projective (obj x) where
  factors {E F} f e he := by
    have : Epi (e.app x) := inferInstance
    obtain ⟨a, ha⟩ := (AddCommGrpCat.epi_iff_surjective (e.app x)).1 this
      (homEquiv x F f)
    refine ⟨desc E x a, ?_⟩
    apply (homEquiv x F).injective
    rw [homEquiv_comp]
    change e.app x ((desc E x a).app x (FreeAbelianGroup.of (𝟙 x))) = _
    simpa only [desc_of, E.map_id, AddCommGrpCat.id_apply] using ha

end CategoryTheory.FreeAbelianRepresentable
