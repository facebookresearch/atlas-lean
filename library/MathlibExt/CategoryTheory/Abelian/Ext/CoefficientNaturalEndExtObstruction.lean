/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SplitTargetUnitExtImage

/-!
# Endpoint obstructions from natural endomorphisms

A natural endomorphism of the source identity functor acts on both endpoints of Ext. These
actions agree on coefficient images. Their difference therefore detects classes outside that
image.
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

/-- Let $C,D$ be abelian categories, $F:C\to D$ an exact additive functor, and
$\sigma:\mathrm{id}_C\to\mathrm{id}_C$ a natural endomorphism. For $X,Y\in C$ and
$n\in\mathbb N$, define the additive endpoint obstruction on $\operatorname{Ext}^n_D(FX,FY)$
by $a\mapsto[F\sigma_X]; a-a; [F\sigma_Y]$. -/
def coefficientNaturalEndObstruction (X Y : C) (n : ℕ) :
    Ext.{wD} (F.obj X) (F.obj Y) n →+ Ext.{wD} (F.obj X) (F.obj Y) n :=
  (mk₀ (F.map (σ.app X))).precomp (F.obj Y) (zero_add n) -
    (mk₀ (F.map (σ.app Y))).postcomp (F.obj X) (add_zero n)

/-- Let $C,D$ be abelian categories, $F:C\to D$ an exact additive functor, and
$\sigma:\mathrm{id}_C\to\mathrm{id}_C$ a natural endomorphism. The endpoint obstruction of
$F_*e$ is zero for every $e\in\operatorname{Ext}^n_C(X,Y)$. -/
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

/-- Let $C,D$ be abelian categories, $F:C\to D$ an exact additive functor, and
$\sigma:\mathrm{id}_C\to\mathrm{id}_C$ a natural endomorphism. A class
$a\in\operatorname{Ext}^n_D(FX,FY)$ with nonzero endpoint obstruction is not $F_*e$ for any
$e\in\operatorname{Ext}^n_C(X,Y)$. -/
lemma not_exists_coefficient_image_of_naturalEndObstruction_ne_zero
    {X Y : C} {n : ℕ} (a : Ext.{wD} (F.obj X) (F.obj Y) n)
    (ha : coefficientNaturalEndObstruction F σ X Y n a ≠ 0) :
    ¬ ∃ e : Ext.{wC} X Y n, e.mapExactFunctor F = a := by
  rintro ⟨e, rfl⟩
  exact ha (coefficientNaturalEndObstruction_mapExactFunctor F σ e)

/-- Let $C,D$ be abelian categories, $F:C\to D$ an exact additive functor, and
$\sigma:\mathrm{id}_C\to\mathrm{id}_C$ a natural endomorphism. Let also $G:D\to C$ be exact
additive, $\eta:\mathrm{id}_C\to GF$, and $r:GFY\to Y$ retract $\eta_Y$. Nonzero endpoint
obstruction of $a$ implies nonzero split-unit image obstruction of $a$. -/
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
