/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientForget

/-!
# Original restriction of coefficient rings in module-valued Ext

Let $F:\mathcal C\to\mathcal D$ be arbitrary, with $\mathcal C$ a category and
$\mathcal D$ abelian, and let $\theta:A\to\operatorname{End}(F)$ be a ring map.
For a ring map $r:B\to A$, the original coefficient action of $\theta r$ is the
restriction of the original $A^{\mathrm{op}}$-module action along $r^{\mathrm{op}}$.

The existing restriction-of-scalars composition isomorphism retains every original
Ext group and both original source and target maps. Every component map is identity;
no exactness or additivity of $F$ is required.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w u v u' v' uA uB

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {A : Type uA} [Ring A] {B : Type uB} [Ring B]
variable (F : C ⥤ D) (θ : A →+* End F) (r : B →+* A) (X : C) (n : ℕ)

/-- **Original evaluation of a restricted coefficient ring.** For an arbitrary
functor $F$ into an abelian category, a coefficient ring map $\theta$ and $r:B\to A$,
the opposite evaluation of $\theta r$ is the original evaluation of $\theta$
after $r^{\mathrm{op}}$.

Source: derived here.
-/
theorem coefficientExtRestriction_evaluation :
    ((((evaluation C D).obj X).mapEndRingHom F).comp (θ.comp r)).op =
      ((((evaluation C D).obj X).mapEndRingHom F).comp θ).op.comp r.op := by
  ext b
  apply MulOpposite.unop_injective
  apply End.ext
  rfl

/-- **The original target-functor restriction isomorphism.** For an arbitrary
coefficient functor $F$, a ring map $\theta:A\to\operatorname{End}(F)$ and $r:B\to A$,
the existing scalar-restriction composition comparison identifies the target Ext
functor for $\theta r$ with restriction of the original target functor along $r^{\mathrm{op}}$.

Source: derived here.
-/
def coefficientExtTargetRestrictionIso :
    F.coefficientExtTargetFunctor (θ.comp r) X n ≅
      F.coefficientExtTargetFunctor θ X n ⋙ ModuleCat.restrictScalars r.op :=
  Functor.isoWhiskerLeft (Ext.SourceEnd.functor (F.obj X) n)
      (ModuleCat.restrictScalarsComp' r.op
        ((((evaluation C D).obj X).mapEndRingHom F).comp θ).op
        ((((evaluation C D).obj X).mapEndRingHom F).comp (θ.comp r)).op
        (F.coefficientExtRestriction_evaluation θ r X)) ≪≫
    (Functor.associator (Ext.SourceEnd.functor (F.obj X) n)
      (ModuleCat.restrictScalars ((((evaluation C D).obj X).mapEndRingHom F).comp θ).op)
      (ModuleCat.restrictScalars r.op)).symm

/-- **The original forward restriction value.** For arbitrary $F$, coefficient
ring maps $\theta,r$ and source object $X$, the target restriction comparison is
identity on every original Ext class.

Source: derived here.
-/
theorem coefficientExtTargetRestrictionIso_hom_apply (Y : D)
    (ξ : (F.coefficientExtTargetFunctor (θ.comp r) X n).obj Y) :
    (F.coefficientExtTargetRestrictionIso θ r X n).hom.app Y ξ =
      (show Ext.{w} (F.obj X) Y n from ξ) :=
  ModuleCat.restrictScalarsComp'App_hom_apply _ _ _ _ (Ext.SourceEnd.object (F.obj X) n Y) ξ

/-- **The original inverse restriction value.** For arbitrary $F$ and coefficient
ring maps $\theta,r$, the inverse scalar-restriction comparison is also identity
on every original group $\operatorname{Ext}^n(F(X),Y)$.

Source: derived here.
-/
theorem coefficientExtTargetRestrictionIso_inv_apply (Y : D)
    (ξ : (F.coefficientExtTargetFunctor θ X n ⋙ ModuleCat.restrictScalars r.op).obj Y) :
    (F.coefficientExtTargetRestrictionIso θ r X n).inv.app Y ξ =
      (show Ext.{w} (F.obj X) Y n from ξ) :=
  ModuleCat.restrictScalarsComp'App_inv_apply _ _ _ _ (Ext.SourceEnd.object (F.obj X) n Y) ξ

variable {X}

/-- **Original restriction of the complete bifunctor.** For an arbitrary coefficient
functor $F$ and ring maps $\theta:A\to\operatorname{End}(F)$, $r:B\to A$, the module-valued
Ext bifunctor for $\theta r$ is naturally isomorphic to restriction of the original
bifunctor along $r^{\mathrm{op}}$, with its original maps retained.

Source: derived here.
-/
def coefficientExtRestrictionIso (n : ℕ) :
    F.coefficientExtFunctor (θ.comp r) n ≅
      F.coefficientExtFunctor θ n ⋙
        (Functor.whiskeringRight D (ModuleCat.{w} Aᵐᵒᵖ) (ModuleCat.{w} Bᵐᵒᵖ)).obj
          (ModuleCat.restrictScalars r.op) :=
  NatIso.ofComponents (fun X => F.coefficientExtTargetRestrictionIso θ r X.unop n) (by
    intro X X' f
    ext Y ξ
    change (F.coefficientExtTargetRestrictionIso θ r X'.unop n).hom.app Y
        (F.coefficientExtSourceMap (θ.comp r) n f.unop Y ξ) =
      (ModuleCat.restrictScalars r.op).map (F.coefficientExtSourceMap θ n f.unop Y)
        ((F.coefficientExtTargetRestrictionIso θ r X.unop n).hom.app Y ξ)
    simp only [coefficientExtTargetRestrictionIso_hom_apply, ModuleCat.restrictScalars.map_apply,
      coefficientExtSourceMap_apply])

end CategoryTheory.Functor
