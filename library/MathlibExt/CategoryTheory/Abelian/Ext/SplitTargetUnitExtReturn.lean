/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.AllDegreeLocalTargetUnitReflection

/-!
# An explicit additive return of Ext coefficient classes

Source-unit precomposition and a target map compose with exact-functor mapping on Ext. A
target retraction makes this return a left inverse of the coefficient map. Source and target
morphisms give its naturality laws.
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

/-- Let $C,D$ be abelian categories, $F:C\to D$ and $G:D\to C$ exact additive functors, and
$\eta:\mathrm{id}_C\to GF$ a natural transformation. For $X,Y\in C$, $n\in\mathbb N$ and
$r:GFY\to Y$, define the additive map
$\operatorname{Ext}^n_D(FX,FY)\to\operatorname{Ext}^n_C(X,Y)$ by $a\mapsto[\eta_X]; G_*a;
[r]$. -/
def splitTargetUnitReturn {Y : C} (r : G.obj (F.obj Y) ⟶ Y) (X : C) (n : ℕ) :
    Ext.{wD} (F.obj X) (F.obj Y) n →+ Ext.{wC} X Y n where
  toFun a :=
    ((mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add n)).comp
      (mk₀ r) (add_zero n)
  map_zero' := by
    simp only [mapExactFunctor_zero, comp_zero, zero_comp]
  map_add' a b := by
    rw [mapExactFunctor_add, comp_add, add_comp]

/-- Let $C,D$ be abelian categories, $F:C\to D$ and $G:D\to C$ exact additive functors, and
$\eta:\mathrm{id}_C\to GF$ a natural transformation. For $t:FX\to FY$ and $r:GFY\to Y$, the
return of $[t]$ in degree zero is $[\eta_X; G(t); r]$. -/
lemma splitTargetUnitReturn_mk₀ {X Y : C} (r : G.obj (F.obj Y) ⟶ Y)
    (t : F.obj X ⟶ F.obj Y) :
    splitTargetUnitReturn F G η r X 0 (mk₀ t) =
      mk₀ (η.app X ≫ G.map t ≫ r) := by
  change ((mk₀ (η.app X)).comp ((mk₀ t).mapExactFunctor G) (zero_add 0)).comp
      (mk₀ r) (add_zero 0) = _
  rw [mapExactFunctor_mk₀ G, mk₀_comp_mk₀, mk₀_comp_mk₀, Category.assoc]

/-- Let $C,D$ be abelian categories, $F:C\to D$ and $G:D\to C$ exact additive functors, and
$\eta:\mathrm{id}_C\to GF$ a natural transformation. For $r:GFY\to Y$ with $\eta_Y;
r=\mathrm{id}_Y$, $X\in C$, $n\in\mathbb N$ and $e\in\operatorname{Ext}^n_C(X,Y)$, returning
$F_*e$ gives $e$. -/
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

/-- Let $C,D$ be abelian categories, $F:C\to D$ and $G:D\to C$ exact additive functors, and
$\eta:\mathrm{id}_C\to GF$ a natural transformation. For $r,s:GFY\to Y$ and
$a\in\operatorname{Ext}^n_D(FX,FY)$, the difference of the two returns is $[\eta_X]; G_*a;
[r-s]$. -/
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

/-- Let $C,D$ be abelian categories, $F:C\to D$ and $G:D\to C$ exact additive functors, and
$\eta:\mathrm{id}_C\to GF$ a natural transformation. If $r,s:GFY\to Y$ both retract
$\eta_Y$, their returns agree on every $F_*e$ with $e\in\operatorname{Ext}^n_C(X,Y)$. -/
lemma splitTargetUnitReturn_choice_on_image {Y : C}
    (r s : G.obj (F.obj Y) ⟶ Y)
    (hr : η.app Y ≫ r = 𝟙 Y) (hs : η.app Y ≫ s = 𝟙 Y)
    (X : C) (n : ℕ) (e : Ext.{wC} X Y n) :
    splitTargetUnitReturn F G η r X n (e.mapExactFunctor F) =
      splitTargetUnitReturn F G η s X n (e.mapExactFunctor F) := by
  rw [splitTargetUnitReturn_mapExactFunctor F G η r hr,
    splitTargetUnitReturn_mapExactFunctor F G η s hs]

/-- Let $C,D$ be abelian categories, $F:C\to D$ and $G:D\to C$ exact additive functors, and
$\eta:\mathrm{id}_C\to GF$ a natural transformation. For $b:X^{\prime}\to X$, $r:GFY\to Y$
and $a\in\operatorname{Ext}^n_D(FX,FY)$, return of $[Fb]; a$ is $[b]$ followed by the return
of $a$. -/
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

/-- Let $C,D$ be abelian categories, $F:C\to D$ and $G:D\to C$ exact additive functors, and
$\eta:\mathrm{id}_C\to GF$ a natural transformation. For $b:Y\to Z$, $r:GFY\to Y$ and
$s:GFZ\to Z$ with $GFb; s=r; b$, return of $a; [Fb]$ through $s$ is the return of $a$
through $r$, followed by $[b]$. -/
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
