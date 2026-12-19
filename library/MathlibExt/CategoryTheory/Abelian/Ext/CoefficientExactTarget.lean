/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientYoneda
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Exact target transport for arbitrary coefficient-source functors

Let $F:\mathcal C\to\mathcal D$ be arbitrary, $\mathcal D,\mathcal E$ abelian and
$\theta:A\to\operatorname{End}(F)$ a ring map. An additive exact functor
$H:\mathcal D\to\mathcal E$ gives the original Ext map at the objects $F(X),Y$.
The coefficient action maps by the existing whiskering functor to the original action
on $HF$, so this Ext map is an actual coefficient-linear module morphism.

Use a common Ext universe for the source and target module categories. The map is
natural in both original source and target maps, retains higher right Yoneda
operators and composes by the existing exact Ext composition law. Exactness is required
of $H$; the original source-object functor $F$ remains arbitrary.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w u v u' v' u'' v'' u''' v''' uA

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {E : Type u''} [Category.{v''} E] [Abelian E] [HasExt.{w} E]
variable {A : Type uA} [Ring A]
variable (F : C ⥤ D) (θ : A →+* End F)
variable (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- **The original exact-target coefficient ring map.** For arbitrary $F$, a ring
map $\theta:A\to\operatorname{End}(F)$ and an additive exact target functor $H$, the
existing whiskering functor maps the coefficients to their original endomorphisms of $HF$.

Source: derived here.
-/
def coefficientExtExactTargetRing : A →+* End (F ⋙ H) :=
  (((Functor.whiskeringRight C D E).obj H).mapEndRingHom F).comp θ

/-- **The original transported coefficient component.** For arbitrary $F$, a
coefficient ring map $\theta$ and exact additive $H$, the transported coefficient at
$X$ is precisely the original image under $H$ of $(\theta(a))_X$.

Source: derived here.
-/
theorem coefficientExtExactTargetRing_app (a : A) (X : C) :
    (F.coefficientExtExactTargetRing θ H a).asHom.app X = H.map ((θ a).asHom.app X) := by
  change (((Functor.whiskeringRight C D E).obj H).mapEndRingHom F (θ a)).asHom.app X = _
  rw [Functor.mapEndRingHom_asHom]

/-- **The original coefficient-linear exact Ext map.** For arbitrary $F$, a ring
map $\theta$ and exact additive $H$, its existing Ext map is an actual morphism from
the coefficient module at $F(X),Y$ to the transported module at $H(F(X)),H(Y)$.

Source: derived here.
-/
def coefficientExtExactTargetMap (X : C) (Y : D) (n : ℕ) :
    (F.coefficientExtTargetFunctor θ X n).obj Y ⟶
      ((F ⋙ H).coefficientExtTargetFunctor (F.coefficientExtExactTargetRing θ H) X n).obj
        (H.obj Y) :=
  ModuleCat.ofHom
    { toFun := fun ξ => (show Ext.{w} (F.obj X) Y n from ξ).mapExactFunctor H
      map_add' := (H.mapExtAddHom (F.obj X) Y n).map_add
      map_smul' := fun a ξ => by
        change (a • (show (F.coefficientExtTargetFunctor θ X n).obj Y from ξ)).mapExactFunctor H =
          a • (show ((F ⋙ H).coefficientExtTargetFunctor
            (F.coefficientExtExactTargetRing θ H) X n).obj (H.obj Y) from ξ.mapExactFunctor H)
        rw [coefficientExtTargetFunctor_smul, coefficientExtTargetFunctor_smul,
          Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, coefficientExtExactTargetRing_app] }

/-- **The original exact Ext value is retained.** For arbitrary $F$, coefficient
map $\theta$ and additive exact $H$, the coefficient-linear map has exactly the existing
Ext image under $H$ as its value on every original class.

Source: derived here.
-/
@[simp] theorem coefficientExtExactTargetMap_apply (X : C) (Y : D) (n : ℕ)
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    F.coefficientExtExactTargetMap θ H X Y n ξ =
      (show Ext.{w} (F.obj X) Y n from ξ).mapExactFunctor H := rfl

/-- **Original target naturality.** For arbitrary $F$ and a coefficient map $\theta$,
the exact Ext maps of additive exact $H$ give a coefficient-linear natural transformation
in the original target objects of $\mathcal D$.

Source: derived here.
-/
def coefficientExtExactTargetNatTrans (X : C) (n : ℕ) :
    F.coefficientExtTargetFunctor θ X n ⟶
      H ⋙ (F ⋙ H).coefficientExtTargetFunctor (F.coefficientExtExactTargetRing θ H) X n where
  app Y := F.coefficientExtExactTargetMap θ H X Y n
  naturality {Y Y'} f := by
    ext ξ
    change (ξ.comp (Ext.mk₀ f) (add_zero n)).mapExactFunctor H =
      (ξ.mapExactFunctor H).comp (Ext.mk₀ (H.map f)) (add_zero n)
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]

/-- **Original source and target naturality together.** For arbitrary $F$, a
coefficient map $\theta$ and additive exact $H$, its original Ext map gives a natural
transformation of the coefficient module-valued bifunctors with both original variables.

Source: derived here.
-/
def coefficientExtExactTargetNat (n : ℕ) :
    F.coefficientExtFunctor θ n ⟶
      (F ⋙ H).coefficientExtFunctor (F.coefficientExtExactTargetRing θ H) n ⋙
        (Functor.whiskeringLeft D E (ModuleCat.{w} Aᵐᵒᵖ)).obj H where
  app X := F.coefficientExtExactTargetNatTrans θ H X.unop n
  naturality {X X'} f := by
    ext Y ξ
    change ((Ext.mk₀ (F.map f.unop)).comp ξ (zero_add n)).mapExactFunctor H =
      (Ext.mk₀ (H.map (F.map f.unop))).comp (ξ.mapExactFunctor H) (zero_add n)
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]

/-- **Original higher right operators are retained.** For arbitrary $F$,
a coefficient ring map $\theta$ and additive exact $H$, its coefficient-linear Ext maps
retain every original right Yoneda factor under the original mapped coefficient action.

Source: derived here.
-/
theorem coefficientExtExactTargetMap_postcomp (X : C) {Y Z : D} {p q t : ℕ}
    (β : Ext.{w} Y Z q) (h : p + q = t)
    (ξ : (F.coefficientExtTargetFunctor θ X p).obj Y) :
    F.coefficientExtExactTargetMap θ H X Z t (F.coefficientExtPostcomp θ X β h ξ) =
      (F ⋙ H).coefficientExtPostcomp (F.coefficientExtExactTargetRing θ H) X
        (β.mapExactFunctor H) h (F.coefficientExtExactTargetMap θ H X Y p ξ) := by
  change (ξ.comp β h).mapExactFunctor H = (ξ.mapExactFunctor H).comp (β.mapExactFunctor H) h
  rw [Ext.mapExactFunctor_comp]

variable {E' : Type u'''} [Category.{v'''} E'] [Abelian E'] [HasExt.{w} E']
variable (G : E ⥤ E') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **Original exact-target composition.** For arbitrary $F$, a coefficient map
$\theta$ and additive exact target functors $H,G$, their coefficient-linear maps have the
same original values as the exact Ext map of the composite target functor $GH$.

Source: derived here.
-/
theorem coefficientExtExactTargetMap_comp (X : C) (Y : D) (n : ℕ)
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj Y) :
    F.coefficientExtExactTargetMap θ (H ⋙ G) X Y n ξ =
      (F ⋙ H).coefficientExtExactTargetMap (F.coefficientExtExactTargetRing θ H) G X
        (H.obj Y) n (F.coefficientExtExactTargetMap θ H X Y n ξ) :=
  Ext.comp_mapExactFunctor ξ H G

end CategoryTheory.Functor
