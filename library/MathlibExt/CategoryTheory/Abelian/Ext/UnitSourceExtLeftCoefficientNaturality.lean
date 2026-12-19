/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtTransfer

/-!
# Arbitrary left coefficient maps commute with compatible source-unit Ext transfer

A natural transformation between two arbitrary source functors gives a native
degree-zero precomposition on coefficient Ext classes. The exact return functor
maps that actual coefficient morphism. When the two original source units form
their actual morphism square, their native transfers agree. The square's
difference also gives an explicit additive transfer defect, with no exactness
or invertibility premise on either left source functor.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.Abelian.Ext

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F H : C ⥤ D) (G : D ⥤ C) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (η : 𝟭 C ⟶ F ⋙ G) (θ : 𝟭 C ⟶ H ⋙ G) (τ : F ⟶ H)

/-- **The actual left coefficient/source-unit difference is an explicit native Ext defect.**
Let $C,D$ be abelian with independent category and Ext worlds, let $F,H:C\to D$
be arbitrary and let $G:D\to C$ be exact additive.
Fix actual units $\eta:\mathrm{id}_C\to GF$, $\theta:\mathrm{id}_C\to GH$,
a natural map $\tau:F\to H$, original $X,Y$, coefficient target $Z$,
actual $r:GZ\to Y$, $n\in\mathbb N$ and $a\in\operatorname{Ext}^n_D(HX,Z)$.
The transfer difference is
$[\eta_X;G\tau_X-\theta_X];G_*a;[r]$.
Native coefficient mapping and degree-zero composition earn this defect formula,
without an expected Ext square or exactness of the left functors.

Source: derived here. -/
lemma unitSourceExtTransfer_left_coefficient_defect {X Y : C} {Z : D}
    (r : G.obj Z ⟶ Y) (n : ℕ) (a : Ext.{wD} (H.obj X) Z n) :
    unitSourceExtTransfer F G η r n ((mk₀ (τ.app X)).comp a (zero_add n)) -
        unitSourceExtTransfer H G θ r n a =
      ((mk₀ (η.app X ≫ G.map (τ.app X) - θ.app X)).comp
        (a.mapExactFunctor G) (zero_add n)).comp (mk₀ r) (add_zero n) := by
  change ((mk₀ (η.app X)).comp
      (((mk₀ (τ.app X)).comp a (zero_add n)).mapExactFunctor G)
      (zero_add n)).comp (mk₀ r) (add_zero n) -
    ((mk₀ (θ.app X)).comp (a.mapExactFunctor G) (zero_add n)).comp
      (mk₀ r) (add_zero n) = _
  rw [mapExactFunctor_comp G, mapExactFunctor_mk₀ G, mk₀_comp_mk₀_assoc]
  simp only [sub_eq_add_neg, mk₀_add, mk₀_neg, add_comp, neg_comp]

/-- **Compatible actual left coefficient and source-unit maps give equal native transfers.**
Let $C,D,F,H,G,\eta,\theta,\tau$ have the original hypotheses with only $G$
exact additive. Fix original $X,Y$, coefficient target $Z$, actual $r:GZ\to Y$
and the original morphism equation $\eta_X;G\tau_X=\theta_X$.
For every $n\in\mathbb N$ and actual $a\in\operatorname{Ext}^n_D(HX,Z)$,
transfer of $[\tau_X];a$ with $\eta$ equals transfer of $a$ with $\theta$.
The actual source-unit difference is zero in the native defect formula.
The natural coefficient map need not be invertible.

Source: derived here. -/
lemma unitSourceExtTransfer_left_coefficient {X Y : C} {Z : D}
    (r : G.obj Z ⟶ Y) (hX : η.app X ≫ G.map (τ.app X) = θ.app X)
    (n : ℕ) (a : Ext.{wD} (H.obj X) Z n) :
    unitSourceExtTransfer F G η r n ((mk₀ (τ.app X)).comp a (zero_add n)) =
      unitSourceExtTransfer H G θ r n a := by
  apply sub_eq_zero.mp
  rw [unitSourceExtTransfer_left_coefficient_defect F H G η θ τ r n a, hX]
  simp only [sub_self, mk₀_zero, zero_comp]

end CategoryTheory.Abelian.Ext
