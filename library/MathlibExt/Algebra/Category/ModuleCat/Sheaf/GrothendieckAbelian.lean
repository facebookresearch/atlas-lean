/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced

/-!
# Sheaves of modules on a site with a small dense family of objects

Let `R` be a sheaf of rings on a site `(C, J)` whose presheaves of abelian groups have an exact
sheafification functor. For an object `X` of `C`, morphisms from the free sheaf of modules
`SheafOfModules.freeYoneda R X` to a sheaf of modules `M` correspond to sections of `M` over `X`.

If `G : C₀ ⥤ C` is a cover-dense functor from a small category, then the sheaves of modules
`freeYoneda R (G.obj X)` form a small separating family, and the category of sheaves of `R`-modules
is a Grothendieck abelian category, although `C` itself may be large.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe v u

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{v})
  [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- The free sheaf of modules on an object `X` of a site with a sheaf of rings `R`: the sheaf
associated with the presheaf that sends an object `U` to the free `R(U)`-module on the set of
morphisms from `U` to `X`. -/
noncomputable def freeYoneda (X : C) : SheafOfModules.{v} R :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).obj
    ((PresheafOfModules.free R.obj).obj (yoneda.obj X))

/-- Morphisms from the free sheaf of modules on `X` to a sheaf of modules `M` correspond to the
sections of `M` over `X`. -/
noncomputable def freeYonedaEquiv {X : C} {M : SheafOfModules.{v} R} :
    (freeYoneda R X ⟶ M) ≃ M.val.obj (op X) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ _).trans
    PresheafOfModules.freeYonedaEquiv

variable {R}

/-- The correspondence between morphisms from the free sheaf of modules on `X` to a sheaf of modules
and sections over `X` is natural in the sheaf of modules. -/
lemma freeYonedaEquiv_comp {X : C} {M N : SheafOfModules.{v} R} (z : freeYoneda R X ⟶ M)
    (f : M ⟶ N) : freeYonedaEquiv R (z ≫ f) = f.val.app (op X) (freeYonedaEquiv R z) :=
  congr_arg PresheafOfModules.freeYonedaEquiv
    ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv_naturality_right z f)

section

variable {C₀ : Type*} [Category* C₀] (G : C₀ ⥤ C) [G.IsCoverDense J]

omit [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}] in
private lemma hom_ext_of_isCoverDense {M N : SheafOfModules.{v} R} {f g : M ⟶ N}
    (h : ∀ X (m : M.val.obj (op (G.obj X))), f.val.app _ m = g.val.app _ m) : f = g := by
  ext U m
  let N' := (sheafCompose J (CategoryTheory.forget AddCommGrpCat.{v})).obj ⟨_, N.isSheaf⟩
  refine Functor.IsCoverDense.ext (K := J) G N' U.unop fun X a ↦ ?_
  exact (PresheafOfModules.naturality_apply f.val a.op m).symm.trans
    ((h X _).trans (PresheafOfModules.naturality_apply g.val a.op m))

variable (R) in
/-- Let `R` be a sheaf of rings on a site. Assume that presheaves of abelian groups on this site
have an exact sheafification functor and that the morphisms it inverts are the locally bijective
ones. If `G` is a cover-dense functor to this site, then the free sheaves of modules on the objects
in the image of `G` form a separating family of sheaves of `R`-modules. -/
theorem isSeparating_freeYoneda :
    (ObjectProperty.ofObj fun X ↦ freeYoneda R (G.obj X)).IsSeparating := by
  intro M N f g h
  refine hom_ext_of_isCoverDense G fun X m ↦ ?_
  obtain ⟨z, rfl⟩ := (freeYonedaEquiv R).surjective m
  rw [← freeYonedaEquiv_comp, ← freeYonedaEquiv_comp, h _ ⟨X⟩ z]

end

private lemma hasExactColimitsOfShape_presheafOfModules (R : Cᵒᵖ ⥤ RingCat.{v}) (K : Type v)
    [SmallCategory K] [IsFiltered K] :
    HasExactColimitsOfShape K (PresheafOfModules.{v} R) :=
  ⟨⟨fun _ _ _ ↦ ⟨fun {F} ↦
    have : PreservesLimit F (colim (J := K) ⋙ PresheafOfModules.toPresheaf R) :=
      preservesLimit_of_natIso _ (preservesColimitNatIso (PresheafOfModules.toPresheaf R)).symm
    preservesLimit_of_reflects_of_preserves _ (PresheafOfModules.toPresheaf R)⟩⟩⟩

variable (R) in
/-- Let `R` be a sheaf of rings on a site. Assume that presheaves of abelian groups on this site
have an exact sheafification functor and that the morphisms it inverts are the locally bijective
ones. If there is a cover-dense functor from a small category to this site, then the category of
sheaves of `R`-modules is a Grothendieck abelian category. -/
theorem isGrothendieckAbelian_of_isCoverDense {C₀ : Type v} [Category* C₀] (G : C₀ ⥤ C)
    [G.IsCoverDense J] : IsGrothendieckAbelian.{v} (SheafOfModules.{v} R) where
  locallySmall := ⟨fun M N ↦ small_of_injective
    (f := fun (f : M ⟶ N) (X : C₀) (m : M.val.obj (op (G.obj X))) ↦ f.val.app _ m)
    fun _ _ h ↦ hom_ext_of_isCoverDense G fun X m ↦ congr_fun (congr_fun h X) m⟩
  hasFilteredColimitsOfSize := ⟨fun _ ↦ ⟨fun _ ↦ inferInstance⟩⟩
  ab5OfSize := ⟨fun K _ _ ↦
    have := hasExactColimitsOfShape_presheafOfModules R.obj K
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).hasExactColimitsOfShape K⟩
  hasSeparator := by
    have : HasColimitsOfSize.{v, v} (SheafOfModules.{v} R) := inferInstance
    have : HasColimitsOfShape (Discrete C₀) (SheafOfModules.{v} R) :=
      HasColimitsOfSize.has_colimits_of_shape _
    have : HasCoproduct fun X ↦ freeYoneda R (G.obj X) := HasColimitsOfShape.has_colimit _
    exact ⟨_, (isSeparating_freeYoneda R G).isSeparator_coproduct⟩

end SheafOfModules
