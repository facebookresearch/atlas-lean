/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Native Ext transfer through an exact return functor and an arbitrary source functor

An actual source unit and a map from the returned coefficient target compose
with native Ext mapping. Only the return functor needs exactness. The source
functor and the coefficient target need not arise from an exact coefficient
image, so this transfer also applies to nonexact scalar extension. An actual
adjunction counit gives a canonical class whose transfer is the native return
image by the original right-triangle equation.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.Abelian.Ext

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) (G : D ⥤ C) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (η : 𝟭 C ⟶ F ⋙ G)

/-- **An actual source unit transfers native Ext from an arbitrary coefficient target.**
Let $C,D$ be abelian with independent category and Ext worlds, let $F:C\to D$
be any functor and let $G:D\to C$ be exact additive.
Fix an actual $\eta:\mathrm{id}_C\to GF$, original $X,Y$, coefficient target
$Z:D$, actual $r:GZ\to Y$ and $n\in\mathbb N$.
The transfer sends $a\in\operatorname{Ext}^n_D(FX,Z)$ to
$[\eta_X];G_*a;[r]\in\operatorname{Ext}^n_C(X,Y)$.
It is the composition of native additive coefficient mapping and degree-zero
precomposition and postcomposition. Additivity or exactness of $F$ is not required.

Source: derived here. -/
def unitSourceExtTransfer {X Y : C} {Z : D} (r : G.obj Z ⟶ Y) (n : ℕ) :
    Ext.{wD} (F.obj X) Z n →+ Ext.{wC} X Y n :=
  ((mk₀ r).postcomp X (add_zero n)).comp
    (((mk₀ (η.app X)).precomp (G.obj Z) (zero_add n)).comp
      (G.mapExtAddHom (F.obj X) Z n))

/-- **The degree-zero native transfer reads its actual original composite morphism.**
Let $C,D,F,G,\eta$ have the original hypotheses with only $G$ exact additive.
For original $X,Y$, arbitrary coefficient target $Z$, actual $r:GZ\to Y$ and
$t:FX\to Z$, the transfer of $[t]$ is $[\eta_X;G(t);r]$.
Native exact-functor mapping through $G$ and degree-zero composition give the
formula, including source functors that do not preserve short exact sequences.

Source: derived here. -/
lemma unitSourceExtTransfer_mk₀ {X Y : C} {Z : D}
    (r : G.obj Z ⟶ Y) (t : F.obj X ⟶ Z) :
    unitSourceExtTransfer F G η r 0 (mk₀ t) = mk₀ (η.app X ≫ G.map t ≫ r) := by
  change ((mk₀ (η.app X)).comp ((mk₀ t).mapExactFunctor G) (zero_add 0)).comp
      (mk₀ r) (add_zero 0) = _
  rw [mapExactFunctor_mk₀ G, mk₀_comp_mk₀, mk₀_comp_mk₀, Category.assoc]

/-- **The native transfer commutes with every actual original source morphism.**
Let $C,D,F,G,\eta$ have the original hypotheses with arbitrary $F$ and exact
additive $G$. Fix original $b:X'\to X$, $Y$, coefficient target $Z$,
actual $r:GZ\to Y$, $n\in\mathbb N$ and $a\in\operatorname{Ext}^n_D(FX,Z)$.
Transferring $[Fb];a$ equals $[b]$ followed by the transfer of $a$.
The actual source-unit naturality equation and native degree-zero associativity
prove this law without an exact-functor Ext action of $F$.

Source: derived here. -/
lemma unitSourceExtTransfer_precomp {X' X Y : C} {Z : D}
    (r : G.obj Z ⟶ Y) (b : X' ⟶ X) (n : ℕ) (a : Ext.{wD} (F.obj X) Z n) :
    unitSourceExtTransfer F G η r n ((mk₀ (F.map b)).comp a (zero_add n)) =
      (mk₀ b).comp (unitSourceExtTransfer F G η r n a) (zero_add n) := by
  have hη := η.naturality b
  change b ≫ η.app X = η.app X' ≫ G.map (F.map b) at hη
  change ((mk₀ (η.app X')).comp
      (((mk₀ (F.map b)).comp a (zero_add n)).mapExactFunctor G) (zero_add n)).comp
      (mk₀ r) (add_zero n) =
    (mk₀ b).comp (((mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add n)).comp
      (mk₀ r) (add_zero n)) (zero_add n)
  rw [mapExactFunctor_comp G, mapExactFunctor_mk₀ G,
    mk₀_comp_mk₀_assoc, ← hη, ← comp_assoc_of_third_deg_zero, mk₀_comp_mk₀_assoc]

/-- **An actual target square gives native transfer naturality for arbitrary coefficient targets.**
Let $C,D,F,G,\eta$ have the original hypotheses with arbitrary $F$ and exact
additive $G$. Fix original $X,Y,Y'$, coefficient targets $Z,Z'$, actual maps
$q:Z\to Z'$, $b:Y\to Y'$, $r:GZ\to Y$, $s:GZ'\to Y'$ and $Gq;s=r;b$.
For every $n\in\mathbb N$ and actual $a\in\operatorname{Ext}^n_D(FX,Z)$,
transferring $a;[q]$ through $s$ equals its transfer through $r$, followed by $[b]$.
The hypothesis is the original morphism square, not the resulting Ext equality.

Source: derived here. -/
lemma unitSourceExtTransfer_postcomp {X Y Y' : C} {Z Z' : D}
    (r : G.obj Z ⟶ Y) (s : G.obj Z' ⟶ Y') (q : Z ⟶ Z') (b : Y ⟶ Y')
    (hq : G.map q ≫ s = r ≫ b) (n : ℕ) (a : Ext.{wD} (F.obj X) Z n) :
    unitSourceExtTransfer F G η s n (a.comp (mk₀ q) (add_zero n)) =
      (unitSourceExtTransfer F G η r n a).comp (mk₀ b) (add_zero n) := by
  change ((mk₀ (η.app X)).comp
      ((a.comp (mk₀ q) (add_zero n)).mapExactFunctor G) (zero_add n)).comp
      (mk₀ s) (add_zero n) =
    (((mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add n)).comp
      (mk₀ r) (add_zero n)).comp (mk₀ b) (add_zero n)
  rw [mapExactFunctor_comp G, mapExactFunctor_mk₀ G,
    ← comp_assoc_of_third_deg_zero, comp_assoc_of_second_deg_zero, mk₀_comp_mk₀, hq]
  rw [comp_assoc_of_second_deg_zero, mk₀_comp_mk₀]

/-- **The actual adjunction counit supplies a native class with its exact return image.**
Let $C,D$ be abelian with independent category and Ext worlds, let $F:C\to D$
be arbitrary, let $G:D\to C$ be exact additive and fix an actual adjunction
$F\dashv G$. For coefficient objects $M,Z$, $n\in\mathbb N$ and actual
$a\in\operatorname{Ext}^n_D(M,Z)$, transfer of $[\varepsilon_M];a$ from $FGM$
to $Z$, using $\eta_{GM}$ and the identity of $GZ$, is exactly $G_*a$.
The native right-triangle equation cancels the actual source-unit/counit pair.
No exactness or mapped-projectivity hypothesis on $F$ is used.

Source: derived here. -/
lemma unitSourceExtTransfer_counit (adj : F ⊣ G) {M Z : D}
    (n : ℕ) (a : Ext.{wD} M Z n) :
    unitSourceExtTransfer F G adj.unit (𝟙 (G.obj Z)) n
        ((mk₀ (adj.counit.app M)).comp a (zero_add n)) =
      a.mapExactFunctor G := by
  change ((mk₀ (adj.unit.app (G.obj M))).comp
      (((mk₀ (adj.counit.app M)).comp a (zero_add n)).mapExactFunctor G)
      (zero_add n)).comp (mk₀ (𝟙 (G.obj Z))) (add_zero n) = _
  rw [mapExactFunctor_comp G, mapExactFunctor_mk₀ G, mk₀_comp_mk₀_assoc,
    adj.right_triangle_components M, mk₀_id_comp, comp_mk₀_id]

end CategoryTheory.Abelian.Ext
