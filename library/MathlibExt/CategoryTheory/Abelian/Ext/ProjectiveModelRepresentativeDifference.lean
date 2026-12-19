/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Actual difference lifts of original projective-boundary representatives

Two actual original representatives of one short-exact boundary class differ
by an actual Ext-degree lift through the original middle object. Native exactness
constructs it in every degree. Exact coefficients preserve its original equation,
without asserting uniqueness of representatives or requiring mapped projectivity.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {S : ShortComplex C} (hS : S.ShortExact)

/-- **Two original boundary representatives have an actual original middle-object difference lift.**
Fix abelian $C$ with category worlds $u_C,v_C$ and native $\mathrm{HasExt}^{w_C}$,
actual short exact $S=(K\to^iP\to X)$, original $Y:C$, and $n\in\mathbb N$.
For actual $\alpha_1,\alpha_2\in\operatorname{Ext}^n(K,Y)$ with
$[S];\alpha_1=[S];\alpha_2\in\operatorname{Ext}^{n+1}(X,Y)$,
there is an actual $a\in\operatorname{Ext}^n(P,Y)$ satisfying
$\operatorname{mk}_0(i);a=\alpha_1-\alpha_2$.
Native additivity makes the difference's boundary zero, and the native original
Ext exact sequence earns the lift. No projectivity, desired lift, unique
representative or comparison isomorphism is assumed.

Source: derived here. -/
lemma exists_original_projective_boundary_representative_difference_lift
    {Y : C} (n : ℕ) (α₁ α₂ : Ext.{wC} S.X₁ Y n)
    (hα : hS.extClass.comp α₁ (Nat.add_comm 1 n) =
      hS.extClass.comp α₂ (Nat.add_comm 1 n)) :
    ∃ a : Ext.{wC} S.X₂ Y n,
      (Ext.mk₀ S.f).comp a (zero_add n) = α₁ - α₂ := by
  have hz : hS.extClass.comp (α₁ - α₂) (Nat.add_comm 1 n) = 0 := by
    rw [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, hα, add_neg_cancel]
  exact Ext.contravariant_sequence_exact₁ hS Y (α₁ - α₂) (Nat.add_comm 1 n) hz

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **Exact coefficients preserve the earned original representative-difference lift.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F:C\to D$, original short exact $S=(K\to^iP\to X)$, original $Y:C$,
$n\in\mathbb N$ and actual $\alpha_1,\alpha_2\in\operatorname{Ext}^n(K,Y)$
with equal original boundaries $[S];\alpha_1=[S];\alpha_2$.
There is actual $a\in\operatorname{Ext}^n(P,Y)$ with
$\operatorname{mk}_0(i);a=\alpha_1-\alpha_2$ and
$\operatorname{mk}_0(Fi);\operatorname{Ext}(F)(a)=
\operatorname{Ext}(F)(\alpha_1)-\operatorname{Ext}(F)(\alpha_2)$.
The first equation is earned in the original native Ext sequence, and the second
is its exact coefficient image. No projectivity of either middle object,
fullness, target-lift hypothesis or expected comparison is required.

Source: derived here. -/
lemma exists_original_projective_boundary_difference_lift_with_coefficient
    {Y : C} (n : ℕ) (α₁ α₂ : Ext.{wC} S.X₁ Y n)
    (hα : hS.extClass.comp α₁ (Nat.add_comm 1 n) =
      hS.extClass.comp α₂ (Nat.add_comm 1 n)) :
    ∃ a : Ext.{wC} S.X₂ Y n,
      (Ext.mk₀ S.f).comp a (zero_add n) = α₁ - α₂ ∧
      (Ext.mk₀ (F.map S.f)).comp (a.mapExactFunctor F) (zero_add n) =
        α₁.mapExactFunctor F - α₂.mapExactFunctor F := by
  obtain ⟨a, ha⟩ := exists_original_projective_boundary_representative_difference_lift hS n α₁ α₂ hα
  refine ⟨a, ha, ?_⟩
  have hm := congrArg (fun b : Ext.{wC} S.X₁ Y n => b.mapExactFunctor F) ha
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] at hm
  have hs : (α₁ - α₂).mapExactFunctor F = α₁.mapExactFunctor F - α₂.mapExactFunctor F :=
    (F.mapExtAddHom S.X₁ Y n).map_sub α₁ α₂
  exact hm.trans hs

end CategoryTheory.ShortComplex.ShortExact
