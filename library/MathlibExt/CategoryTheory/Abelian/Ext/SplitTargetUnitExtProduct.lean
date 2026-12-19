/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SplitTargetUnitExtReturn

/-!
# The actual middle-unit defect controls products of native Ext returns

The explicit coefficient return respects the left action of every original
Yoneda class. It need not preserve products of two arbitrary coefficient
classes. Their returned product inserts the actual middle map consisting of
the target return followed by the source unit. Subtracting the identity from
that middle map gives an exact product-defect formula in native Ext.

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

/-- **The native Ext return respects the actual original left Yoneda action.**
Let $C,D$ be abelian with independent category and Ext worlds, let $F,G$ be
exact additive and let $\eta:\mathrm{id}_C\to GF$ be an actual natural map.
For original $X,Y,Z$, actual $r:GFZ\to Z$, $p+q=n$, original
$e\in\operatorname{Ext}^p_C(X,Y)$ and actual coefficient
$a\in\operatorname{Ext}^q_D(FY,FZ)$, returning $F_*e;a$ gives
$e$ followed by the return of $a$.
The actual Ext naturality equation for $\eta$ proves this left-action law.
No target retraction or original projectivity is needed.

Source: derived here. -/
lemma splitTargetUnitReturn_original_left_action {X Y Z : C}
    (r : G.obj (F.obj Z) ⟶ Z) (p q n : ℕ) (h : p + q = n)
    (e : Ext.{wC} X Y p) (a : Ext.{wD} (F.obj Y) (F.obj Z) q) :
    splitTargetUnitReturn F G η r X n ((e.mapExactFunctor F).comp a h) =
      e.comp (splitTargetUnitReturn F G η r Y q a) h := by
  have hunit : (mk₀ (η.app X)).comp
      ((e.mapExactFunctor F).mapExactFunctor G) (zero_add p) =
    e.comp (mk₀ (η.app Y)) (add_zero p) := by
    rw [← comp_mapExactFunctor e F G]
    simpa only [id_mapExactFunctor] using
      (mapExactFunctor_comp_mk₀_natTransApp e η).symm
  change ((mk₀ (η.app X)).comp
      (((e.mapExactFunctor F).comp a h).mapExactFunctor G)
      (zero_add n)).comp (mk₀ r) (add_zero n) =
    e.comp (((mk₀ (η.app Y)).comp (a.mapExactFunctor G) (zero_add q)).comp
      (mk₀ r) (add_zero q)) h
  rw [mapExactFunctor_comp G,
    ← comp_assoc (mk₀ (η.app X)) ((e.mapExactFunctor F).mapExactFunctor G)
      (a.mapExactFunctor G) (zero_add p) h (by simpa only [zero_add] using h),
    hunit, comp_assoc_of_second_deg_zero, comp_assoc_of_third_deg_zero]

/-- **Two returned native Ext classes insert the actual middle return-unit composite.**
Let $C,D,F,G,\eta$ have the original exact additive hypotheses and fix original
$X,Y,Z$, actual $r:GFY\to Y$, $s:GFZ\to Z$, $p+q=n$ and coefficient classes
$a\in\operatorname{Ext}^p_D(FX,FY)$, $b\in\operatorname{Ext}^q_D(FY,FZ)$.
Their two returns compose as
$[\eta_X];G_*a;[r;\eta_Y];G_*b;[s]$.
Native degree-zero associativity proves this exact middle-map characteristic;
the middle map is not assumed to be the identity.

Source: derived here. -/
lemma splitTargetUnitReturn_product_middle {X Y Z : C}
    (r : G.obj (F.obj Y) ⟶ Y) (s : G.obj (F.obj Z) ⟶ Z)
    (p q n : ℕ) (h : p + q = n)
    (a : Ext.{wD} (F.obj X) (F.obj Y) p)
    (b : Ext.{wD} (F.obj Y) (F.obj Z) q) :
    (splitTargetUnitReturn F G η r X p a).comp
        (splitTargetUnitReturn F G η s Y q b) h =
      ((((mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add p)).comp
        (mk₀ (r ≫ η.app Y)) (add_zero p)).comp
          (b.mapExactFunctor G) h).comp (mk₀ s) (add_zero n) := by
  change (((mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add p)).comp
      (mk₀ r) (add_zero p)).comp
    (((mk₀ (η.app Y)).comp (b.mapExactFunctor G) (zero_add q)).comp
      (mk₀ s) (add_zero q)) h = _
  rw [← comp_assoc_of_third_deg_zero, ← comp_assoc_of_second_deg_zero,
    comp_assoc_of_second_deg_zero
      ((mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add p))
      (mk₀ r) (mk₀ (η.app Y)) (add_zero p), mk₀_comp_mk₀]

/-- **The actual middle-unit difference is the precise native Ext product defect.**
Let $C,D,F,G,\eta$ have the original exact additive hypotheses and fix original
$X,Y,Z$, actual $r:GFY\to Y$, $s:GFZ\to Z$, $p+q=n$ and actual coefficient
classes $a,b$ of degrees $p,q$.
The product of their two returns minus the return of $a;b$ is
$[\eta_X];G_*a;[r;\eta_Y-\mathrm{id}_{GFY}];G_*b;[s]$.
The actual product characteristic and native additivity give this formula.
The law $\eta_Y;r=\mathrm{id}_Y$ does not replace its opposite composite
$r;\eta_Y$ by the identity.

Source: derived here. -/
lemma splitTargetUnitReturn_product_defect {X Y Z : C}
    (r : G.obj (F.obj Y) ⟶ Y) (s : G.obj (F.obj Z) ⟶ Z)
    (p q n : ℕ) (h : p + q = n)
    (a : Ext.{wD} (F.obj X) (F.obj Y) p)
    (b : Ext.{wD} (F.obj Y) (F.obj Z) q) :
    (splitTargetUnitReturn F G η r X p a).comp
        (splitTargetUnitReturn F G η s Y q b) h -
      splitTargetUnitReturn F G η s X n (a.comp b h) =
    ((((mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add p)).comp
      (mk₀ (r ≫ η.app Y - 𝟙 (G.obj (F.obj Y)))) (add_zero p)).comp
        (b.mapExactFunctor G) h).comp (mk₀ s) (add_zero n) := by
  rw [splitTargetUnitReturn_product_middle F G η r s p q n h a b]
  change _ - ((mk₀ (η.app X)).comp
      ((a.comp b h).mapExactFunctor G) (zero_add n)).comp
      (mk₀ s) (add_zero n) = _
  rw [mapExactFunctor_comp G,
    ← comp_assoc (mk₀ (η.app X)) (a.mapExactFunctor G) (b.mapExactFunctor G)
      (zero_add p) h (by simpa only [zero_add] using h)]
  simp only [sub_eq_add_neg, mk₀_add, mk₀_neg, comp_add, comp_neg,
    add_comp, neg_comp, comp_mk₀_id]

end CategoryTheory.Abelian.Ext
