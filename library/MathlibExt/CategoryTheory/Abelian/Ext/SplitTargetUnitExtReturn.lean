/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.AllDegreeLocalTargetUnitReflection

/-!
# An explicit additive return of native Ext classes at a split target unit

An exact coefficient functor and an exact return functor act on native Ext.
The source component of their unit and an original target retraction turn this
action into an explicit additive map back to the original Ext group. Native
Ext naturality proves that this map returns every original coefficient class.
The target retraction is required at one object; no natural return on all
targets is supplied.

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

/-- **An actual target map gives an explicit additive return of coefficient Ext classes.**
Let $C,D$ be abelian categories with independent category and Ext worlds,
$F:C\to D$ and $G:D\to C$ exact additive functors, and
$\eta:\mathrm{id}_C\to GF$ an actual natural transformation.
For original $X,Y$, $n\in\mathbb N$ and $r:GFY\to Y$, the return sends
$a\in\operatorname{Ext}^n_D(FX,FY)$ to
$[\eta_X];G_*a;[r]\in\operatorname{Ext}^n_C(X,Y)$.
Native coefficient mapping and both degree-zero compositions make it additive.
The construction uses no projectivity, injectivity or expected Ext isomorphism.

Source: derived here. -/
def splitTargetUnitReturn {Y : C} (r : G.obj (F.obj Y) ⟶ Y) (X : C) (n : ℕ) :
    Ext.{wD} (F.obj X) (F.obj Y) n →+ Ext.{wC} X Y n where
  toFun a :=
    ((mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add n)).comp
      (mk₀ r) (add_zero n)
  map_zero' := by
    simp only [mapExactFunctor_zero, comp_zero, zero_comp]
  map_add' a b := by
    rw [mapExactFunctor_add, comp_add, add_comp]

/-- **The degree-zero native Ext return reads the actual original descended morphism.**
Let $C,D,F,G,\eta$ have the original exact additive hypotheses, fix original
$X,Y$ and actual $r:GFY\to Y$, and let $t:FX\to FY$ be a coefficient morphism.
The explicit return of $[t]\in\operatorname{Ext}^0_D(FX,FY)$ is
$[\eta_X;G(t);r]\in\operatorname{Ext}^0_C(X,Y)$.
Native exact-functor mapping and degree-zero composition give the readout,
without assuming an original lift of $t$ or a target unit retraction.

Source: derived here. -/
lemma splitTargetUnitReturn_mk₀ {X Y : C} (r : G.obj (F.obj Y) ⟶ Y)
    (t : F.obj X ⟶ F.obj Y) :
    splitTargetUnitReturn F G η r X 0 (mk₀ t) =
      mk₀ (η.app X ≫ G.map t ≫ r) := by
  change ((mk₀ (η.app X)).comp ((mk₀ t).mapExactFunctor G) (zero_add 0)).comp
      (mk₀ r) (add_zero 0) = _
  rw [mapExactFunctor_mk₀ G, mk₀_comp_mk₀, mk₀_comp_mk₀, Category.assoc]

/-- **The explicit return recovers every original native Ext class.**
Let $C,D,F,G,\eta$ have the original hypotheses above, and fix an actual
$r:GFY\to Y$ with $\eta_Y;r=\mathrm{id}_Y$.
For every original $X$, $n\in\mathbb N$ and
$e\in\operatorname{Ext}^n_C(X,Y)$, returning its coefficient image gives $e$.
The native Ext naturality equation for $\eta$ moves the source unit to the
target, where the actual retraction cancels it. All category and Ext worlds
remain independent.

Source: derived here. -/
lemma splitTargetUnitReturn_mapExactFunctor {Y : C}
    (r : G.obj (F.obj Y) ⟶ Y) (hr : η.app Y ≫ r = 𝟙 Y)
    (X : C) (n : ℕ) (e : Ext.{wC} X Y n) :
    splitTargetUnitReturn F G η r X n (e.mapExactFunctor F) = e := by
  change ((mk₀ (η.app X)).comp
    ((e.mapExactFunctor F).mapExactFunctor G) (zero_add n)).comp
      (mk₀ r) (add_zero n) = e
  rw [← comp_mapExactFunctor e F G]
  have hη := mapExactFunctor_comp_mk₀_natTransApp e η
  rw [id_mapExactFunctor] at hη
  rw [← hη, comp_assoc_of_second_deg_zero, mk₀_comp_mk₀, hr, comp_mk₀_id]

/-- **Two actual target maps have an explicit native Ext difference.**
Let $C,D,F,G,\eta$ have the original exact additive hypotheses.
For actual $r,s:GFY\to Y$, original $X$, $n\in\mathbb N$ and a coefficient
class $a\in\operatorname{Ext}^n_D(FX,FY)$, the difference of its two returns
is $[\eta_X];G_*a;[r-s]$.
This equation records target-choice dependence on arbitrary coefficient
classes without assuming that either target map retracts the unit.

Source: derived here. -/
lemma splitTargetUnitReturn_sub {Y : C} (r s : G.obj (F.obj Y) ⟶ Y)
    (X : C) (n : ℕ) (a : Ext.{wD} (F.obj X) (F.obj Y) n) :
    splitTargetUnitReturn F G η r X n a - splitTargetUnitReturn F G η s X n a =
      ((mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add n)).comp
        (mk₀ (r - s)) (add_zero n) := by
  change ((mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add n)).comp
      (mk₀ r) (add_zero n) -
    ((mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add n)).comp
      (mk₀ s) (add_zero n) = _
  simp only [sub_eq_add_neg, mk₀_add, mk₀_neg, comp_add, comp_neg]

/-- **Every original coefficient image is independent of the target retraction.**
Let $C,D,F,G,\eta$ have the original exact additive hypotheses and fix actual
$r,s:GFY\to Y$ satisfying $\eta_Y;r=\eta_Y;s=\mathrm{id}_Y$.
For every original $X$, $n\in\mathbb N$ and native class
$e\in\operatorname{Ext}^n_C(X,Y)$, the two explicit returns of $F_*e$ agree.
Both equal the actual original class, without a global natural retraction or
an image-projectivity assumption.

Source: derived here. -/
lemma splitTargetUnitReturn_choice_on_image {Y : C}
    (r s : G.obj (F.obj Y) ⟶ Y)
    (hr : η.app Y ≫ r = 𝟙 Y) (hs : η.app Y ≫ s = 𝟙 Y)
    (X : C) (n : ℕ) (e : Ext.{wC} X Y n) :
    splitTargetUnitReturn F G η r X n (e.mapExactFunctor F) =
      splitTargetUnitReturn F G η s X n (e.mapExactFunctor F) := by
  rw [splitTargetUnitReturn_mapExactFunctor F G η r hr,
    splitTargetUnitReturn_mapExactFunctor F G η s hs]

/-- **The explicit native Ext return commutes with every original source map.**
Let $C,D,F,G,\eta$ have the original exact additive hypotheses and fix an
actual $r:GFY\to Y$. For original $a:X'\to X$, $n\in\mathbb N$ and
$e\in\operatorname{Ext}^n_D(FX,FY)$, returning $[Fa];e$ equals
$[a]$ followed by the return of $e$.
The source component of the actual natural transformation $\eta$ gives the
equation. The target map need not retract the unit for this naturality law.

Source: derived here. -/
lemma splitTargetUnitReturn_precomp {X' X Y : C}
    (r : G.obj (F.obj Y) ⟶ Y) (a : X' ⟶ X) (n : ℕ)
    (e : Ext.{wD} (F.obj X) (F.obj Y) n) :
    splitTargetUnitReturn F G η r X' n
        ((mk₀ (F.map a)).comp e (zero_add n)) =
      (mk₀ a).comp (splitTargetUnitReturn F G η r X n e) (zero_add n) := by
  have hη := η.naturality a
  change a ≫ η.app X = η.app X' ≫ G.map (F.map a) at hη
  change ((mk₀ (η.app X')).comp
      (((mk₀ (F.map a)).comp e (zero_add n)).mapExactFunctor G)
      (zero_add n)).comp (mk₀ r) (add_zero n) =
    (mk₀ a).comp
      (((mk₀ (η.app X)).comp (e.mapExactFunctor G) (zero_add n)).comp
        (mk₀ r) (add_zero n)) (zero_add n)
  rw [mapExactFunctor_comp G, mapExactFunctor_mk₀ G,
    mk₀_comp_mk₀_assoc, ← hη,
    ← comp_assoc_of_third_deg_zero, mk₀_comp_mk₀_assoc]

/-- **An actual target-retraction square gives native Ext return naturality.**
Let $C,D,F,G,\eta$ have the original exact additive hypotheses.
Fix original $b:Y\to Z$ and actual $r:GFY\to Y$, $s:GFZ\to Z$ such that
$GFb;s=r;b$. For every original $X$, $n\in\mathbb N$ and
$e\in\operatorname{Ext}^n_D(FX,FY)$, returning $e;[Fb]$ with $s$ equals
the return of $e$ with $r$, followed by $[b]$.
The displayed square is a square of the original target maps, not an assumed
equation on the resulting Ext classes.

Source: derived here. -/
lemma splitTargetUnitReturn_postcomp {X Y Z : C}
    (r : G.obj (F.obj Y) ⟶ Y) (s : G.obj (F.obj Z) ⟶ Z)
    (b : Y ⟶ Z) (hb : G.map (F.map b) ≫ s = r ≫ b) (n : ℕ)
    (e : Ext.{wD} (F.obj X) (F.obj Y) n) :
    splitTargetUnitReturn F G η s X n
        (e.comp (mk₀ (F.map b)) (add_zero n)) =
      (splitTargetUnitReturn F G η r X n e).comp (mk₀ b) (add_zero n) := by
  change ((mk₀ (η.app X)).comp
      ((e.comp (mk₀ (F.map b)) (add_zero n)).mapExactFunctor G)
      (zero_add n)).comp (mk₀ s) (add_zero n) =
    (((mk₀ (η.app X)).comp (e.mapExactFunctor G) (zero_add n)).comp
      (mk₀ r) (add_zero n)).comp (mk₀ b) (add_zero n)
  rw [mapExactFunctor_comp G, mapExactFunctor_mk₀ G,
    ← comp_assoc_of_third_deg_zero, comp_assoc_of_second_deg_zero,
    mk₀_comp_mk₀, hb]
  rw [comp_assoc_of_second_deg_zero, mk₀_comp_mk₀]

end CategoryTheory.Abelian.Ext
