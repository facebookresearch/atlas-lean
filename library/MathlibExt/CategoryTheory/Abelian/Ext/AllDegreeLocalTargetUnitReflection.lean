/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# All-degree reflection from a split fixed-target unit component

Native exact coefficient composition and the naturality law for the original
unit identify a zero coefficient image with a zero original class after
postcomposition by that unit. A retraction only at the fixed target object
then kills the original class. No global recovery map or Ext isomorphism factory
is constructed; native map and Yoneda composition APIs are reused.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.Abelian.Ext

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) (G : D ⥤ C) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (η : 𝟭 C ⟶ F ⋙ G)

/-- **A split fixed-target unit reflects zero classes in every native Ext degree.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F:C\to D$, $G:D\to C$, and actual natural $\eta:\mathrm{Id}_C\to FG$.
For fixed original $Y:C$, let actual $r:GFY\to Y$ satisfy $\eta_Y;r=\mathrm{id}_Y$.
For arbitrary original $X:C$, $n\in\mathbb N$ and $e\in\operatorname{Ext}^n_C(X,Y)$,
$\operatorname{Ext}(F)(e)=0$ if and only if $e=0$.
Native exact composition gives $\operatorname{Ext}(GF)(e)=0$; original unit
naturality gives $e;\operatorname{mk}_0(\eta_Y)=0$. Postcomposition by
$\operatorname{mk}_0(r)$ and the actual target retraction recover $e=0$.
No global natural return map, fullness, enough-projectives hypothesis, mapped
projectivity or expected Ext isomorphism is assumed.

Source: derived here. -/
lemma mapExactFunctor_zero_iff_of_split_target_unit
    {Y : C} (r : G.obj (F.obj Y) ⟶ Y) (hr : η.app Y ≫ r = 𝟙 Y)
    {X : C} {n : ℕ} (e : Ext.{wC} X Y n) :
    (e.mapExactFunctor F : Ext.{wD} (F.obj X) (F.obj Y) n) = 0 ↔ e = 0 := by
  constructor
  · intro he
    have hGF : ((e.mapExactFunctor F : Ext.{wD} (F.obj X) (F.obj Y) n).mapExactFunctor G :
        Ext.{wC} (G.obj (F.obj X)) (G.obj (F.obj Y)) n) = 0 := by
      rw [he, mapExactFunctor_zero]
    have hcomp : (e.mapExactFunctor (F ⋙ G) :
        Ext.{wC} (G.obj (F.obj X)) (G.obj (F.obj Y)) n) =
        (e.mapExactFunctor F : Ext.{wD} (F.obj X) (F.obj Y) n).mapExactFunctor G :=
      comp_mapExactFunctor e F G
    have hη := mapExactFunctor_comp_mk₀_natTransApp (F := 𝟭 C) (G := F ⋙ G) e η
    rw [id_mapExactFunctor, hcomp, hGF, comp_zero] at hη
    have h := congrArg (fun a : Ext.{wC} X (G.obj (F.obj Y)) n =>
      a.comp (mk₀ r) (add_zero n)) hη
    rw [comp_assoc_of_second_deg_zero, mk₀_comp_mk₀, hr, zero_comp] at h
    exact (comp_mk₀_id e).symm.trans h
  · intro he
    rw [he, mapExactFunctor_zero]

/-- **A split fixed-target unit makes the native coefficient Ext map injective.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F:C\to D$, $G:D\to C$, actual natural $\eta:\mathrm{Id}_C\to FG$, and fixed $Y:C$
with actual $r:GFY\to Y$, $\eta_Y;r=\mathrm{id}_Y$.
For every original $X$ and $n\in\mathbb N$, the native additive map
$\operatorname{Ext}^n_C(X,Y)\to\operatorname{Ext}^n_D(FX,FY)$ is injective.
A difference of classes with equal images has zero image by native additivity;
the proved fixed-target unit criterion kills that original difference.
No global recovery factory, fullness or original/mapped projectivity is assumed.

Source: derived here. -/
lemma mapExtAddHom_injective_of_split_target_unit
    {Y : C} (r : G.obj (F.obj Y) ⟶ Y) (hr : η.app Y ≫ r = 𝟙 Y) (X : C) (n : ℕ) :
    Function.Injective (F.mapExtAddHom X Y n :
      Ext.{wC} X Y n →+ Ext.{wD} (F.obj X) (F.obj Y) n) := by
  intro a b hab
  have hz : ((a - b).mapExactFunctor F : Ext.{wD} (F.obj X) (F.obj Y) n) = 0 := by
    change (F.mapExtAddHom X Y n) (a - b) = 0
    rw [map_sub, hab, sub_self]
  exact sub_eq_zero.mp ((mapExactFunctor_zero_iff_of_split_target_unit F G η r hr (a - b)).1 hz)

/-- **Any genuine lost native Ext class obstructs a retraction of its fixed target unit.**
Fix abelian $C,D$ with independent category and Ext worlds, exact additive
$F:C\to D$, $G:D\to C$, actual natural $\eta:\mathrm{Id}_C\to FG$, and original
$X,Y:C$, $n\in\mathbb N$.
If actual $e\in\operatorname{Ext}^n_C(X,Y)$ is nonzero and its native $F$-image
vanishes, then no $r:GFY\to Y$ satisfies $\eta_Y;r=\mathrm{id}_Y$.
The all-degree fixed-target reflection theorem would kill $e$ from any such
actual retraction. No expected unit nonsplitting or model comparison is assumed.

Source: derived here. -/
lemma target_unit_no_retraction_of_nonzero_lost_class
    {X Y : C} {n : ℕ} (e : Ext.{wC} X Y n) (he : e ≠ 0)
    (hF : (e.mapExactFunctor F : Ext.{wD} (F.obj X) (F.obj Y) n) = 0) :
    ¬ ∃ r : G.obj (F.obj Y) ⟶ Y, η.app Y ≫ r = 𝟙 Y := by
  rintro ⟨r, hr⟩
  exact he ((mapExactFunctor_zero_iff_of_split_target_unit F G η r hr e).1 hF)

end CategoryTheory.Abelian.Ext
