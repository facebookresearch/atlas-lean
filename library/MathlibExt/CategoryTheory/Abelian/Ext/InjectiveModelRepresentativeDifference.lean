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
# Actual difference prelifts of original injective-boundary representatives

Two actual original representatives with equal Yoneda boundary readouts differ
by an actual Ext-degree prelift through the original middle object. Native
covariant exactness earns the prelift, and exact coefficients preserve its
original equation without mapped injectivity or a model-choice isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {T : ShortComplex C} (hT : T.ShortExact)

/-- **Two original boundary representatives have an actual original middle-object difference
prelift.**
Fix abelian $C$ with category worlds $u_C,v_C$ and native $\mathrm{HasExt}^{w_C}$,
actual short exact $T=(Y\to I\to^qQ)$, original $X:C$, and $n\in\mathbb N$.
For actual $\beta_1,\beta_2\in\operatorname{Ext}^n(X,Q)$ with
$\beta_1;[T]=\beta_2;[T]\in\operatorname{Ext}^{n+1}(X,Y)$,
there is actual $b\in\operatorname{Ext}^n(X,I)$ satisfying
$b;\operatorname{mk}_0(q)=\beta_1-\beta_2$.
Native additivity makes the original difference's boundary zero, and native
covariant Ext exactness supplies the prelift. No injectivity, desired prelift,
unique representative or comparison isomorphism is assumed.

Source: derived here. -/
lemma exists_original_injective_boundary_representative_difference_prelift
    {X : C} (n : ℕ) (β₁ β₂ : Ext.{wC} X T.X₃ n)
    (hβ : β₁.comp hT.extClass rfl = β₂.comp hT.extClass rfl) :
    ∃ b : Ext.{wC} X T.X₂ n,
      b.comp (Ext.mk₀ T.g) (add_zero n) = β₁ - β₂ := by
  have hz : (β₁ - β₂).comp hT.extClass rfl = 0 := by
    rw [sub_eq_add_neg, Ext.add_comp, Ext.neg_comp, hβ, add_neg_cancel]
  exact Ext.covariant_sequence_exact₃ X hT (β₁ - β₂) rfl hz

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **Exact coefficients preserve the earned original representative-difference prelift.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F:C\to D$, original short exact $T=(Y\to I\to^qQ)$, original $X:C$,
$n\in\mathbb N$ and actual $\beta_1,\beta_2\in\operatorname{Ext}^n(X,Q)$
with equal original boundaries $\beta_1;[T]=\beta_2;[T]$.
There is actual $b\in\operatorname{Ext}^n(X,I)$ with
$b;\operatorname{mk}_0(q)=\beta_1-\beta_2$ and
$\operatorname{Ext}(F)(b);\operatorname{mk}_0(Fq)=
\operatorname{Ext}(F)(\beta_1)-\operatorname{Ext}(F)(\beta_2)$.
The original native covariant sequence earns $b$, and the native additive exact
coefficient map gives its displayed image. Neither original nor mapped injectivity,
fullness, target-prelift hypothesis or expected model comparison is required.

Source: derived here. -/
lemma exists_original_injective_boundary_difference_prelift_with_coefficient
    {X : C} (n : ℕ) (β₁ β₂ : Ext.{wC} X T.X₃ n)
    (hβ : β₁.comp hT.extClass rfl = β₂.comp hT.extClass rfl) :
    ∃ b : Ext.{wC} X T.X₂ n,
      b.comp (Ext.mk₀ T.g) (add_zero n) = β₁ - β₂ ∧
      (b.mapExactFunctor F).comp (Ext.mk₀ (F.map T.g)) (add_zero n) =
        β₁.mapExactFunctor F - β₂.mapExactFunctor F := by
  obtain ⟨b, hb⟩ :=
    exists_original_injective_boundary_representative_difference_prelift hT n β₁ β₂ hβ
  refine ⟨b, hb, ?_⟩
  have hm := congrArg (fun a : Ext.{wC} X T.X₃ n => a.mapExactFunctor F) hb
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] at hm
  have hs : (β₁ - β₂).mapExactFunctor F = β₁.mapExactFunctor F - β₂.mapExactFunctor F :=
    (F.mapExtAddHom X T.X₃ n).map_sub β₁ β₂
  exact hm.trans hs

end CategoryTheory.ShortComplex.ShortExact
