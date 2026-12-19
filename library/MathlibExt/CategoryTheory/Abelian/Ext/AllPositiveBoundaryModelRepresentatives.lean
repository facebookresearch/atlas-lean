/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# All-positive-degree actual projective and injective boundary representatives

Native positive Ext vanishing from the original projective middle and into the
original injective middle earns both degree-lowering representatives. Exact
additive coefficients transport their actual Yoneda boundary formulas; no
mapped projectivity/injectivity or all-degree comparison factory is introduced.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)

/-- **Original projective and injective models earn both boundary representatives in every
positive degree.**
Fix abelian $C$ with category worlds $u_C,v_C$ and native $\mathrm{HasExt}^{w_C}$,
actual short exact $S=(K\to P\to X)$ and $T=(Y\to I\to Q)$ with native
projective original $P$ and injective original $I$. For every $n\in\mathbb N$
and $e\in\operatorname{Ext}^{n+1}(X,Y)$, there are actual
$\alpha\in\operatorname{Ext}^n(K,Y)$ and $\beta\in\operatorname{Ext}^n(X,Q)$ with
$[S];\alpha=e=\beta;[T]$.
The two original middle objects give native positive Ext vanishing, and native
Ext exactness supplies the representatives. No expected class, acyclic-image
hypothesis, dimension-shifting isomorphism or comparison factory is assumed.

Source: derived here. -/
lemma exists_all_positive_boundary_model_representatives [Projective S.X₂] [Injective T.X₂]
    (n : ℕ) (e : Ext.{wC} S.X₃ T.X₁ (n + 1)) :
    ∃ α : Ext.{wC} S.X₁ T.X₁ n, ∃ β : Ext.{wC} S.X₃ T.X₃ n,
      hS.extClass.comp α (Nat.add_comm 1 n) = e ∧ β.comp hT.extClass rfl = e := by
  have hp : (Ext.mk₀ S.g).comp e (zero_add (n + 1)) = 0 := Ext.eq_zero_of_projective _
  obtain ⟨α, hα⟩ := Ext.contravariant_sequence_exact₃ hS T.X₁ e hp (Nat.add_comm 1 n)
  have hi : e.comp (Ext.mk₀ T.f) (add_zero (n + 1)) = 0 := Ext.eq_zero_of_injective _
  obtain ⟨β, hβ⟩ := Ext.covariant_sequence_exact₁ S.X₃ hT e hi rfl
  exact ⟨α, β, hα, hβ⟩

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **Exact coefficients transport the earned two-model representatives in every positive degree.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F:C\to D$, original short exact $S=(K\to P\to X)$ with projective $P$ and
$T=(Y\to I\to Q)$ with injective $I$.
For $n\in\mathbb N$ and actual $e\in\operatorname{Ext}^{n+1}(X,Y)$, there are
$\alpha\in\operatorname{Ext}^n(K,Y)$ and $\beta\in\operatorname{Ext}^n(X,Q)$ with
$[S];\alpha=e=\beta;[T]$ and
$\operatorname{Ext}(F)(e)=[F(S)];\operatorname{Ext}(F)(\alpha)
=\operatorname{Ext}(F)(\beta);[F(T)]$.
Native original model vanishing earns the inputs; native exact coefficient
composition and original short-exact class characteristics prove both mapped
formulas. No projectivity of $F(P)$, injectivity of $F(I)$, fullness or expected
all-degree comparison is assumed.

Source: derived here. -/
lemma exists_all_positive_boundary_model_representatives_with_coefficient
    [Projective S.X₂] [Injective T.X₂] (n : ℕ) (e : Ext.{wC} S.X₃ T.X₁ (n + 1)) :
    ∃ α : Ext.{wC} S.X₁ T.X₁ n, ∃ β : Ext.{wC} S.X₃ T.X₃ n,
      hS.extClass.comp α (Nat.add_comm 1 n) = e ∧ β.comp hT.extClass rfl = e ∧
      (e.mapExactFunctor F : Ext.{wD} (F.obj S.X₃) (F.obj T.X₁) (n + 1)) =
        (hS.map_of_exact F).extClass.comp (α.mapExactFunctor F) (Nat.add_comm 1 n) ∧
      (e.mapExactFunctor F : Ext.{wD} (F.obj S.X₃) (F.obj T.X₁) (n + 1)) =
        (β.mapExactFunctor F).comp (hT.map_of_exact F).extClass rfl := by
  obtain ⟨α, β, hα, hβ⟩ := exists_all_positive_boundary_model_representatives hS hT n e
  refine ⟨α, β, hα, hβ, ?_, ?_⟩
  · rw [← hα, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  · rw [← hβ, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]

end CategoryTheory.ShortComplex.ShortExact
