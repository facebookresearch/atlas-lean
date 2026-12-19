/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SplitTargetUnitExtImage

/-!
# Original natural endomorphisms obstruct the image of a native Ext coefficient map

A natural endomorphism of the original identity functor acts on both endpoints
of a native Ext class. Every original class has equal endpoint actions, and an
exact additive coefficient functor preserves that equality. A coefficient class
whose two actual endpoint actions differ therefore cannot come from an original
class. With an actual split target unit, this detects a nonzero image obstruction.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.Abelian.Ext

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (σ : 𝟭 C ⟶ 𝟭 C)

/-- **An original natural endomorphism gives an additive coefficient Ext obstruction.**
Let $C,D$ be abelian with independent category and Ext worlds, let
$F:C\to D$ be exact additive, and let
$\sigma:\mathrm{id}_C\to\mathrm{id}_C$ be an actual natural endomorphism.
For original $X,Y$, $n\in\mathbb N$ and an actual coefficient class
$a\in\operatorname{Ext}^n_D(FX,FY)$, the obstruction is
$[F\sigma_X];a-a;[F\sigma_Y]$.
Both native degree-zero compositions are additive on the actual Ext group.

Source: derived here. -/
def coefficientNaturalEndObstruction (X Y : C) (n : ℕ) :
    Ext.{wD} (F.obj X) (F.obj Y) n →+ Ext.{wD} (F.obj X) (F.obj Y) n :=
  (mk₀ (F.map (σ.app X))).precomp (F.obj Y) (zero_add n) -
    (mk₀ (F.map (σ.app Y))).postcomp (F.obj X) (add_zero n)

/-- **Every original native Ext coefficient image has zero natural-end obstruction.**
Let $C,D,F,\sigma$ have the original exact additive hypotheses.
For every original $X,Y$, $n\in\mathbb N$ and actual
$e\in\operatorname{Ext}^n_C(X,Y)$, the two endpoint actions on $F_*e$ agree.
The native Ext naturality law for $\sigma$ is an equality in the original
category; native exact-functor composition then maps it to the coefficient
category. No fullness or projectivity of an image object is assumed.

Source: derived here. -/
lemma coefficientNaturalEndObstruction_mapExactFunctor {X Y : C} {n : ℕ}
    (e : Ext.{wC} X Y n) :
    coefficientNaturalEndObstruction F σ X Y n (e.mapExactFunctor F) = 0 := by
  have hσ := mapExactFunctor_comp_mk₀_natTransApp e σ
  simp only [id_mapExactFunctor] at hσ
  have hm := congrArg (fun b : Ext.{wC} X Y n => b.mapExactFunctor F) hσ
  simp only [mapExactFunctor_comp F, mapExactFunctor_mk₀ F] at hm
  change (mk₀ (F.map (σ.app X))).comp (e.mapExactFunctor F) (zero_add n) -
      (e.mapExactFunctor F).comp (mk₀ (F.map (σ.app Y))) (add_zero n) = 0
  exact sub_eq_zero.mpr hm.symm

/-- **A nonzero original natural-end obstruction proves an actual coefficient class is outside.**
Let $C,D,F,\sigma$ have the original exact additive hypotheses.
For original $X,Y$, $n\in\mathbb N$ and actual coefficient class $a$, if
$[F\sigma_X];a-a;[F\sigma_Y]\ne0$, there is no original native Ext class
$e$ with $F_*e=a$.
This is an obstruction computed from the actual endpoint morphisms, not an
assumption that the original coefficient map fails to be surjective.

Source: derived here. -/
lemma not_exists_coefficient_image_of_naturalEndObstruction_ne_zero
    {X Y : C} {n : ℕ} (a : Ext.{wD} (F.obj X) (F.obj Y) n)
    (ha : coefficientNaturalEndObstruction F σ X Y n a ≠ 0) :
    ¬ ∃ e : Ext.{wC} X Y n, e.mapExactFunctor F = a := by
  rintro ⟨e, rfl⟩
  exact ha (coefficientNaturalEndObstruction_mapExactFunctor F σ e)

/-- **A nonzero endpoint obstruction detects the actual split-unit image obstruction.**
Let $C,D,F,\sigma$ have the original hypotheses, let $G:D\to C$ be exact
additive, and let $\eta:\mathrm{id}_C\to GF$ be an actual natural transformation.
For original $X,Y$, $n\in\mathbb N$ and actual $r:GFY\to Y$ satisfying
$\eta_Y;r=\mathrm{id}_Y$, a coefficient class with nonzero natural-end
obstruction also has nonzero split-unit image obstruction.
The native endpoint computation excludes every original coefficient image,
and the explicit return characterizes that image.

Source: derived here. -/
lemma splitTargetUnitObstruction_ne_zero_of_naturalEndObstruction
    (G : D ⥤ C) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (η : 𝟭 C ⟶ F ⋙ G) {X Y : C}
    (r : G.obj (F.obj Y) ⟶ Y) (hr : η.app Y ≫ r = 𝟙 Y)
    (n : ℕ) (a : Ext.{wD} (F.obj X) (F.obj Y) n)
    (ha : coefficientNaturalEndObstruction F σ X Y n a ≠ 0) :
    splitTargetUnitObstruction F G η r X n a ≠ 0 := by
  intro h
  exact not_exists_coefficient_image_of_naturalEndObstruction_ne_zero F σ a ha
    ((splitTargetUnitObstruction_eq_zero_iff F G η r hr X n a).1 h)

end CategoryTheory.Abelian.Ext
