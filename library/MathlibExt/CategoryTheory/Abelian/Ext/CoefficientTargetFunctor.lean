/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceEndModule
public import MathlibExt.CategoryTheory.Preadditive.FunctorEnd
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Module-valued Ext with natural coefficient rings

Let $\mathcal C$ be a category, $\mathcal D$ an abelian category with Ext groups,
$F:\mathcal C\to\mathcal D$ any functor and $\theta:A\to\operatorname{End}(F)$ a ring map.
Evaluation at $X$ gives $A^{\mathrm{op}}\to\operatorname{End}(F(X))^{\mathrm{op}}$.
Restricting scalars in the existing intrinsic source-End functor gives an
$A^{\mathrm{op}}$-module-valued target functor with underlying groups
$\operatorname{Ext}^n_{\mathcal D}(F(X),Y)$.

Its coefficient action is original source precomposition by $(\theta(a))_X$, and its
target morphisms are original postcomposition. The construction applies to arbitrary
$F$: it uses $F$ on objects and morphisms and supplies no map on Ext induced by $F$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w u v u' v' uA

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {A : Type uA} [Ring A]
variable (F : C ⥤ D) (θ : A →+* End F) (X : C) (n : ℕ)

/-- **The coefficient module-valued target functor.** Let $\mathcal C$ be a category,
$\mathcal D$ abelian, $F:\mathcal C\to\mathcal D$ arbitrary and
$\theta:A\to\operatorname{End}(F)$ a ring map. Original evaluation at $X$ restricts
the existing intrinsic source-End Ext functor to $A^{\mathrm{op}}$-modules.

Source: derived here.
-/
def coefficientExtTargetFunctor : D ⥤ ModuleCat.{w} Aᵐᵒᵖ :=
  Ext.SourceEnd.functor (F.obj X) n ⋙ ModuleCat.restrictScalars
    ((((evaluation C D).obj X).mapEndRingHom F).comp θ).op

/-- **The original intrinsic object is retained.** For a category $\mathcal C$,
an abelian $\mathcal D$, an arbitrary functor $F$ and coefficient ring map $\theta$,
the object at $Y$ is scalar restriction of the original intrinsic Ext module.

Source: derived here.
-/
@[simp] theorem coefficientExtTargetFunctor_obj (Y : D) :
    (F.coefficientExtTargetFunctor θ X n).obj Y =
      (ModuleCat.restrictScalars ((((evaluation C D).obj X).mapEndRingHom F).comp θ).op).obj
        (Ext.SourceEnd.object (F.obj X) n Y) := rfl

/-- **The original coefficient component acts by precomposition.** Let
$\theta:A\to\operatorname{End}(F)$ for an arbitrary functor from a category to an
abelian category. On the module-valued Ext target at $X,Y$, the opposite coefficient
$a$ acts by the original component $(\theta(a^{\mathrm{unop}}))_X$.

Source: derived here.
-/
theorem coefficientExtTargetFunctor_smul (Y : D) (a : Aᵐᵒᵖ)
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    a • ξ = (Ext.mk₀ ((θ a.unop).asHom.app X)).comp
      (show Ext.{w} (F.obj X) Y n from ξ) (zero_add n) := by
  change a • (show (ModuleCat.restrictScalars
    ((((evaluation C D).obj X).mapEndRingHom F).comp θ).op).obj
      (Ext.SourceEnd.object (F.obj X) n Y) from ξ) = _
  rw [ModuleCat.restrictScalars.smul_def]
  change (Ext.mk₀ ((((evaluation C D).obj X).mapEndRingHom F (θ a.unop)).asHom)).comp
    (show Ext.{w} (F.obj X) Y n from ξ) (zero_add n) = _
  rw [Functor.mapEndRingHom_asHom]

/-- **The original target morphism is retained.** For an arbitrary coefficient functor
$F$ into an abelian category and a ring map $\theta:A\to\operatorname{End}(F)$, the
module-valued target map of $f:Y\to Y'$ is original postcomposition by $f$ on Ext.

Source: derived here.
-/
@[simp] theorem coefficientExtTargetFunctor_map_apply {Y Y' : D} (f : Y ⟶ Y')
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    (F.coefficientExtTargetFunctor θ X n).map f ξ =
      (show Ext.{w} (F.obj X) Y n from ξ).comp (Ext.mk₀ f) (add_zero n) := rfl

/-- **The module-valued target functor is additive.** For a category $\mathcal C$,
an abelian $\mathcal D$, an arbitrary functor $F:\mathcal C\to\mathcal D$ and a
coefficient ring map $\theta$, the original target-variable Ext maps preserve addition.

Source: derived here.
-/
theorem coefficientExtTargetFunctor_additive : (F.coefficientExtTargetFunctor θ X n).Additive where
  map_add f g := by
    ext ξ
    change (ξ : Ext.{w} (F.obj X) _ n).comp (Ext.mk₀ (f + g)) (add_zero n) =
      (ξ : Ext.{w} (F.obj X) _ n).comp (Ext.mk₀ f) (add_zero n) +
        (ξ : Ext.{w} (F.obj X) _ n).comp (Ext.mk₀ g) (add_zero n)
    rw [Ext.mk₀_add, Ext.comp_add]

/-- **The original underlying Ext functor.** For a category $\mathcal C$, an abelian
$\mathcal D$, an arbitrary coefficient functor $F$ and coefficient ring map $\theta$,
forgetting the restricted module structure recovers the original Ext target functor
with identity component maps on every group.

Source: derived here.
-/
def coefficientExtTargetFunctorForgetIso :
    F.coefficientExtTargetFunctor θ X n ⋙ forget₂ (ModuleCat.{w} Aᵐᵒᵖ) AddCommGrpCat.{w} ≅
      extFunctorObj (F.obj X) n :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro Y Y' f
    ext ξ
    rfl)

end CategoryTheory.Functor
