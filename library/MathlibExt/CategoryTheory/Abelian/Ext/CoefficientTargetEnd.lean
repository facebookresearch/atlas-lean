/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientSourceFunctor

/-!
# Target endomorphisms of coefficient module-valued Ext

Let $\mathcal C$ be a category, $\mathcal D$ abelian, $F:\mathcal C\to\mathcal D$
arbitrary and $\theta:A\to\operatorname{End}(F)$ a ring map. The scalar-restricted
intrinsic Ext target functor maps $\operatorname{End}(Y)$ into endomorphisms of its
$A^{\mathrm{op}}$-module at $X,Y,n$.

The original target operator is postcomposition by the given endomorphism. It is
coefficient-linear, retains every power and intertwines every original source-variable
map. These maps require no exactness or additivity of the original functor $F$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w u v u' v' uA

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {A : Type uA} [Ring A]
variable (F : C ⥤ D) (θ : A →+* End F) (X : C) (Y : D) (n : ℕ)

/-- **The original target ring representation.** For an arbitrary functor $F$ from
a category to an abelian category and a ring map $\theta:A\to\operatorname{End}(F)$,
the original target endomorphisms act by coefficient-linear endomorphisms of the
module-valued Ext target at $X,Y,n$.

Source: derived here.
-/
def coefficientExtTargetEndRingHom :
    End Y →+* End ((F.coefficientExtTargetFunctor θ X n).obj Y) := by
  letI := F.coefficientExtTargetFunctor_additive θ X n
  exact (F.coefficientExtTargetFunctor θ X n).mapEndRingHom Y

/-- **The original target component.** For an arbitrary coefficient functor $F$
and ring map $\theta$, the target operator of $b\in\operatorname{End}(Y)$ sends
$\xi\in\operatorname{Ext}^n(F(X),Y)$ to original postcomposition by $b$.

Source: derived here.
-/
theorem coefficientExtTargetEndRingHom_apply (b : End Y)
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    (F.coefficientExtTargetEndRingHom θ X Y n b).asHom ξ =
      (show Ext.{w} (F.obj X) Y n from ξ).comp (Ext.mk₀ b.asHom) (add_zero n) := by
  change (F.coefficientExtTargetFunctor θ X n).map b.asHom ξ = _
  exact F.coefficientExtTargetFunctor_map_apply θ X n b.asHom ξ

/-- **Commuting original coefficient and target operators.** For an arbitrary
coefficient functor $F$ and ring map $\theta$, every target endomorphism $b$ acts
linearly over $A^{\mathrm{op}}$ on the original module-valued Ext target.

Source: derived here.
-/
theorem coefficientExtTargetEndRingHom_smul (b : End Y) (a : Aᵐᵒᵖ)
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    (F.coefficientExtTargetEndRingHom θ X Y n b).asHom (a • ξ) =
      a • (F.coefficientExtTargetEndRingHom θ X Y n b).asHom ξ :=
  (F.coefficientExtTargetEndRingHom θ X Y n b).asHom.hom.map_smul a ξ

/-- **Powers of original target operators.** For an arbitrary coefficient functor
$F$ and ring map $\theta$, the target endomorphism representation retains every
natural power in the coefficient-linear module endomorphism ring.

Source: derived here.
-/
theorem coefficientExtTargetEndRingHom_pow (b : End Y) (k : ℕ) :
    F.coefficientExtTargetEndRingHom θ X Y n (b ^ k) =
      (F.coefficientExtTargetEndRingHom θ X Y n b) ^ k :=
  (F.coefficientExtTargetEndRingHom θ X Y n).map_pow b k

variable {X} {X' : C}

/-- **Original source-variable intertwining.** For an arbitrary coefficient
functor $F$, a ring map $\theta$ and $f:X'\to X$, its coefficient-linear source map
intertwines the original target operator of every $b\in\operatorname{End}(Y)$.

Source: derived here.
-/
theorem coefficientExtTargetEndRingHom_source (f : X' ⟶ X) (b : End Y)
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    F.coefficientExtSourceMap θ n f Y ((F.coefficientExtTargetEndRingHom θ X Y n b).asHom ξ) =
      (F.coefficientExtTargetEndRingHom θ X' Y n b).asHom
        (F.coefficientExtSourceMap θ n f Y ξ) := by
  change F.coefficientExtSourceMap θ n f Y ((F.coefficientExtTargetFunctor θ X n).map b.asHom ξ) =
    (F.coefficientExtTargetFunctor θ X' n).map b.asHom (F.coefficientExtSourceMap θ n f Y ξ)
  exact ConcreteCategory.congr_hom ((F.coefficientExtSourceNatTrans θ n f).naturality b.asHom) ξ

end CategoryTheory.Functor
