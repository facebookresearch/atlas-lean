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
# Coefficient-linear higher right Yoneda operators

Let $\mathcal C$ be a category, $\mathcal D$ abelian, $F:\mathcal C\to\mathcal D$
arbitrary and $\theta:A\to\operatorname{End}(F)$ a ring map. For an original class
$\beta\in\operatorname{Ext}^q(Y,Z)$, right Yoneda composition gives a coefficient-linear
map from $\operatorname{Ext}^p(F(X),Y)$ to $\operatorname{Ext}^{p+q}(F(X),Z)$.

The operator retains the original Yoneda value, composes by the original Yoneda product,
and is natural in every original source morphism $F(f)$. Degree-zero right factors are
exactly the original target morphisms of the module-valued coefficient Ext functor.
No exactness or additivity of $F$ is required.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w u v u' v' uA

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {A : Type uA} [Ring A]
variable (F : C ⥤ D) (θ : A →+* End F) (X : C)

/-- **The original coefficient-linear right operator.** For an arbitrary coefficient
functor $F$ from a category to an abelian category, a coefficient ring map $\theta$,
$\beta\in\operatorname{Ext}^q(Y,Z)$ and $p+q=t$, right Yoneda composition is an actual
$A^{\mathrm{op}}$-linear map between the original module-valued Ext groups at $F(X)$.

Source: derived here.
-/
def coefficientExtPostcomp {Y Z : D} {p q t : ℕ} (β : Ext.{w} Y Z q) (h : p + q = t) :
    (F.coefficientExtTargetFunctor θ X p).obj Y ⟶
      (F.coefficientExtTargetFunctor θ X t).obj Z :=
  ModuleCat.ofHom
    { toFun := fun ξ => ξ.comp β h
      map_add' := fun ξ ζ => Ext.add_comp _ _ _ _
      map_smul' := fun a ξ => by
        change (a • (show (F.coefficientExtTargetFunctor θ X p).obj Y from ξ)).comp β h =
          a • (show (F.coefficientExtTargetFunctor θ X t).obj Z from ξ.comp β h)
        rw [coefficientExtTargetFunctor_smul, coefficientExtTargetFunctor_smul]
        exact Ext.comp_assoc (Ext.mk₀ ((θ a.unop).asHom.app X)) ξ β (zero_add p) h
          (by simpa only [zero_add] using h) }

/-- **The original right Yoneda value.** For arbitrary $F$ and a coefficient ring
map $\theta$, the higher coefficient-linear right operator sends each original Ext
class to its original Yoneda product with the given right factor.

Source: derived here.
-/
@[simp] theorem coefficientExtPostcomp_apply {Y Z : D} {p q t : ℕ}
    (β : Ext.{w} Y Z q) (h : p + q = t)
    (ξ : (F.coefficientExtTargetFunctor θ X p).obj Y) :
    F.coefficientExtPostcomp θ X β h ξ =
      (show Ext.{w} (F.obj X) Y p from ξ).comp β h := rfl

/-- **Original degree-zero target maps.** For arbitrary $F$ and a coefficient ring
map $\theta$, the right operator of $\operatorname{mk}_0(f)$ is exactly the original
target morphism of the coefficient module-valued Ext functor.

Source: derived here.
-/
theorem coefficientExtPostcomp_mk₀ {Y Z : D} (f : Y ⟶ Z) (n : ℕ) :
    F.coefficientExtPostcomp θ X (Ext.mk₀ f) (add_zero n) =
      (F.coefficientExtTargetFunctor θ X n).map f := by
  ext ξ
  rfl

/-- **Original right-operator composition.** For arbitrary $F$ and a coefficient
ring map $\theta$, two consecutive coefficient-linear right operators compose by the
original Yoneda product, in every compatible triple of degrees.

Source: derived here.
-/
theorem coefficientExtPostcomp_comp {Y Z W : D} {p q r s v t : ℕ}
    (β : Ext.{w} Y Z q) (γ : Ext.{w} Z W r)
    (hpq : p + q = s) (hqr : q + r = v) (ht : p + q + r = t) :
    F.coefficientExtPostcomp θ X β hpq ≫
        F.coefficientExtPostcomp θ X γ (show s + r = t by omega) =
      F.coefficientExtPostcomp θ X (β.comp γ hqr) (show p + v = t by omega) := by
  ext ξ
  change (ξ.comp β hpq).comp γ (by omega) = ξ.comp (β.comp γ hqr) (by omega)
  exact Ext.comp_assoc ξ β γ hpq hqr ht

variable {X} {X' : C}

/-- **Original source-variable intertwining.** For arbitrary $F$, a coefficient
ring map $\theta$ and $f:X'\to X$, the original coefficient-linear source map
intertwines every higher right Yoneda operator.

Source: derived here.
-/
theorem coefficientExtPostcomp_source {Y Z : D} {p q t : ℕ}
    (β : Ext.{w} Y Z q) (h : p + q = t) (f : X' ⟶ X) :
    F.coefficientExtSourceMap θ p f Y ≫ F.coefficientExtPostcomp θ X' β h =
      F.coefficientExtPostcomp θ X β h ≫ F.coefficientExtSourceMap θ t f Z := by
  ext ξ
  change ((Ext.mk₀ (F.map f)).comp ξ (zero_add p)).comp β h =
    (Ext.mk₀ (F.map f)).comp (ξ.comp β h) (zero_add t)
  exact Ext.comp_assoc (Ext.mk₀ (F.map f)) ξ β (zero_add p) h
    (by simpa only [zero_add] using h)

end CategoryTheory.Functor
