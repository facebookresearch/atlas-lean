/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SplitTargetUnitExtImage
public import MathlibExt.CategoryTheory.Abelian.Ext.SplitTargetUnitExtProduct
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Connecting maps of coefficient returns

Source-unit naturality gives the contravariant connecting law. A morphism from the returned
short exact sequence to the source sequence gives the covariant law. The associated image
obstructions commute with the same connecting maps.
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
$\eta:\mathrm{id}_C\to GF$ a natural transformation. For a short exact sequence $S$ in $C$,
$r:GFY\to Y$, $1+n=n^{\prime}$ and $a\in\operatorname{Ext}^n_D(FS_1,FY)$, return of $[FS];
a$ is $[S]$ followed by return of $a$. -/
lemma splitTargetUnitReturn_contravariant_connecting
    {S : ShortComplex C} (hS : S.ShortExact) {Y : C}
    (r : G.obj (F.obj Y) ⟶ Y) (n n' : ℕ) (h : 1 + n = n')
    (a : Ext.{wD} (F.obj S.X₁) (F.obj Y) n) :
    splitTargetUnitReturn F G η r S.X₃ n'
        ((hS.extClass.mapExactFunctor F).comp a h) =
      hS.extClass.comp (splitTargetUnitReturn F G η r S.X₁ n a) h := by
  exact splitTargetUnitReturn_original_left_action F G η r 1 n n' h hS.extClass a

/-- Let $C,D$ be abelian categories, $F:C\to D$ and $G:D\to C$ exact additive functors, and
$\eta:\mathrm{id}_C\to GF$ a natural transformation. For a short exact sequence $S$ in $C$,
a row morphism $\varphi:GF(S)\to S$, $n+1=n^{\prime}$ and
$a\in\operatorname{Ext}^n_D(FX,FS_3)$, return of $a; [FS]$ through $\varphi_1$ is return of
$a$ through $\varphi_3$, followed by $[S]$. -/
lemma splitTargetUnitReturn_covariant_connecting
    {S : ShortComplex C} (hS : S.ShortExact)
    (φ : (S.map F).map G ⟶ S) (X : C) (n n' : ℕ) (h : n + 1 = n')
    (a : Ext.{wD} (F.obj X) (F.obj S.X₃) n) :
    splitTargetUnitReturn F G η φ.τ₁ X n'
        (a.comp (hS.extClass.mapExactFunctor F) h) =
      (splitTargetUnitReturn F G η φ.τ₃ X n a).comp hS.extClass h := by
  have hφ : ((hS.extClass.mapExactFunctor F).mapExactFunctor G).comp
      (mk₀ φ.τ₁) (add_zero 1) =
    (mk₀ φ.τ₃).comp hS.extClass (zero_add 1) := by
    simpa only [mapExactFunctor_extClass] using
      ShortComplex.ShortExact.extClass_naturality
        ((hS.map_of_exact F).map_of_exact G) hS φ
  change ((mk₀ (η.app X)).comp
      ((a.comp (hS.extClass.mapExactFunctor F) h).mapExactFunctor G)
      (zero_add n')).comp (mk₀ φ.τ₁) (add_zero n') =
    (((mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add n)).comp
      (mk₀ φ.τ₃) (add_zero n)).comp hS.extClass h
  rw [mapExactFunctor_comp G,
    ← comp_assoc (mk₀ (η.app X)) (a.mapExactFunctor G)
      ((hS.extClass.mapExactFunctor F).mapExactFunctor G)
      (zero_add n) h (by simpa only [zero_add] using h),
    comp_assoc_of_third_deg_zero, hφ, ← comp_assoc_of_second_deg_zero]

/-- Let $C,D$ be abelian categories, $F:C\to D$ and $G:D\to C$ exact additive functors, and
$\eta:\mathrm{id}_C\to GF$ a natural transformation. For a short exact sequence $S$,
$r:GFY\to Y$ and $1+n=n^{\prime}$, the image obstruction of $[FS]; a$ equals $[FS]$ followed
by the image obstruction of $a$. -/
lemma splitTargetUnitObstruction_contravariant_connecting
    {S : ShortComplex C} (hS : S.ShortExact) {Y : C}
    (r : G.obj (F.obj Y) ⟶ Y) (n n' : ℕ) (h : 1 + n = n')
    (a : Ext.{wD} (F.obj S.X₁) (F.obj Y) n) :
    splitTargetUnitObstruction F G η r S.X₃ n'
        ((hS.extClass.mapExactFunctor F).comp a h) =
      (hS.extClass.mapExactFunctor F).comp
        (splitTargetUnitObstruction F G η r S.X₁ n a) h := by
  change (hS.extClass.mapExactFunctor F).comp a h -
      (splitTargetUnitReturn F G η r S.X₃ n'
        ((hS.extClass.mapExactFunctor F).comp a h)).mapExactFunctor F =
    (hS.extClass.mapExactFunctor F).comp
      (a - (splitTargetUnitReturn F G η r S.X₁ n a).mapExactFunctor F) h
  rw [splitTargetUnitReturn_contravariant_connecting F G η hS r n n' h,
    mapExactFunctor_comp F]
  simp only [sub_eq_add_neg, comp_add, comp_neg]

/-- Let $C,D$ be abelian categories, $F:C\to D$ and $G:D\to C$ exact additive functors, and
$\eta:\mathrm{id}_C\to GF$ a natural transformation. For a short exact sequence $S$, a row
morphism $\varphi:GF(S)\to S$ and $n+1=n^{\prime}$, the obstruction through $\varphi_1$ of
$a; [FS]$ equals the obstruction through $\varphi_3$ of $a$, followed by $[FS]$. -/
lemma splitTargetUnitObstruction_covariant_connecting
    {S : ShortComplex C} (hS : S.ShortExact)
    (φ : (S.map F).map G ⟶ S) (X : C) (n n' : ℕ) (h : n + 1 = n')
    (a : Ext.{wD} (F.obj X) (F.obj S.X₃) n) :
    splitTargetUnitObstruction F G η φ.τ₁ X n'
        (a.comp (hS.extClass.mapExactFunctor F) h) =
      (splitTargetUnitObstruction F G η φ.τ₃ X n a).comp
        (hS.extClass.mapExactFunctor F) h := by
  change a.comp (hS.extClass.mapExactFunctor F) h -
      (splitTargetUnitReturn F G η φ.τ₁ X n'
        (a.comp (hS.extClass.mapExactFunctor F) h)).mapExactFunctor F =
    (a - (splitTargetUnitReturn F G η φ.τ₃ X n a).mapExactFunctor F).comp
      (hS.extClass.mapExactFunctor F) h
  rw [splitTargetUnitReturn_covariant_connecting F G η hS φ X n n' h,
    mapExactFunctor_comp F]
  simp only [sub_eq_add_neg, add_comp, neg_comp]

end CategoryTheory.Abelian.Ext
