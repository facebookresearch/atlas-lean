/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientYoneda
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Original coefficient-module connecting maps and exact lifts

Let $F:\mathcal C\to\mathcal D$ be arbitrary, with $\mathcal C$ a category and
$\mathcal D$ abelian, and let $\theta:A\to\operatorname{End}(F)$ be a ring map.
An original short exact sequence $S$ in $\mathcal D$ has a Yoneda class
$e_S\in\operatorname{Ext}^1(S_3,S_1)$. Right composition with this class gives the
coefficient-linear connecting map on the module-valued Ext groups at $F(X)$.

The two consecutive composites vanish, and the three original exact-lifting statements
hold for these same module maps. Source-variable maps $F(f)$ intertwine the connecting
operators. All statements use the target short exact sequence itself and require no
exactness or additivity of the arbitrary source-object functor $F$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w u v u' v' uA

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {A : Type uA} [Ring A]
variable (F : C ⥤ D) (θ : A →+* End F) (X : C)
variable {S : ShortComplex D} (hS : S.ShortExact)

/-- **The original coefficient-linear connecting map.** For an arbitrary functor
$F$ into an abelian category, a coefficient ring map $\theta$ and an actual target
short exact sequence $S$, right composition by its original Yoneda class gives the
connecting morphism in the coefficient-module Ext groups at $F(X)$.

Source: derived here.
-/
def coefficientExtConnecting (n m : ℕ) (h : n + 1 = m) :
    (F.coefficientExtTargetFunctor θ X n).obj S.X₃ ⟶
      (F.coefficientExtTargetFunctor θ X m).obj S.X₁ :=
  F.coefficientExtPostcomp θ X hS.extClass h

/-- **The original connecting value.** For an arbitrary $F$, a coefficient ring map
$\theta$ and an actual target short exact sequence, the connecting map sends
$\xi\in\operatorname{Ext}^n(F(X),S_3)$ to its original product with $e_S$.

Source: derived here.
-/
@[simp] theorem coefficientExtConnecting_apply (n m : ℕ) (h : n + 1 = m)
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj S.X₃) :
    F.coefficientExtConnecting θ X hS n m h ξ =
      (show Ext.{w} (F.obj X) S.X₃ n from ξ).comp hS.extClass h := rfl

/-- **The first original zero composite.** For arbitrary $F$, a coefficient ring
map and an actual target short exact sequence, its target map $S_2\to S_3$ followed
by the original coefficient-linear connecting morphism is zero.

Source: derived here.
-/
theorem coefficientExt_target_comp_connecting (n m : ℕ) (h : n + 1 = m) :
    (F.coefficientExtTargetFunctor θ X n).map S.g ≫
      F.coefficientExtConnecting θ X hS n m h = 0 := by
  ext ξ
  change (ξ.comp (Ext.mk₀ S.g) (add_zero n)).comp hS.extClass h = 0
  rw [Ext.comp_assoc_of_second_deg_zero, ShortComplex.ShortExact.comp_extClass, Ext.comp_zero]

/-- **The second original zero composite.** For arbitrary $F$, a coefficient ring
map and an actual target short exact sequence, its original connecting map followed
by the target map $S_1\to S_2$ is zero.

Source: derived here.
-/
theorem coefficientExt_connecting_comp_target (n m : ℕ) (h : n + 1 = m) :
    F.coefficientExtConnecting θ X hS n m h ≫
      (F.coefficientExtTargetFunctor θ X m).map S.f = 0 := by
  ext ξ
  change (ξ.comp hS.extClass h).comp (Ext.mk₀ S.f) (add_zero m) = 0
  rw [Ext.comp_assoc_of_third_deg_zero, ShortComplex.ShortExact.extClass_comp, Ext.comp_zero]

/-- **The original exact lift at the middle target.** For arbitrary $F$, a coefficient
ring map and an actual target short exact sequence, a module-valued Ext class at $S_2$
killed by its target map to $S_3$ lifts through the original target map from $S_1$.

Source: derived here.
-/
theorem coefficientExt_exact_lift_middle (n : ℕ)
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj S.X₂)
    (hξ : (F.coefficientExtTargetFunctor θ X n).map S.g ξ = 0) :
    ∃ ζ : (F.coefficientExtTargetFunctor θ X n).obj S.X₁,
      (F.coefficientExtTargetFunctor θ X n).map S.f ζ = ξ := by
  change (ξ : Ext.{w} (F.obj X) S.X₂ n).comp (Ext.mk₀ S.g) (add_zero n) = 0 at hξ
  obtain ⟨ζ, hζ⟩ := Ext.covariant_sequence_exact₂ (hS := hS) (X := F.obj X) ξ hξ
  exact ⟨ζ, hζ⟩

/-- **The original exact lift before connecting.** For arbitrary $F$, a coefficient
ring map and an actual target short exact sequence, a module-valued class at $S_3$
killed by the original connecting map lifts through the original target map from $S_2$.

Source: derived here.
-/
theorem coefficientExt_exact_lift_before_connecting (n m : ℕ) (h : n + 1 = m)
    (ξ : (F.coefficientExtTargetFunctor θ X n).obj S.X₃)
    (hξ : F.coefficientExtConnecting θ X hS n m h ξ = 0) :
    ∃ ζ : (F.coefficientExtTargetFunctor θ X n).obj S.X₂,
      (F.coefficientExtTargetFunctor θ X n).map S.g ζ = ξ := by
  change (ξ : Ext.{w} (F.obj X) S.X₃ n).comp hS.extClass h = 0 at hξ
  obtain ⟨ζ, hζ⟩ := Ext.covariant_sequence_exact₃ (hS := hS) (X := F.obj X) ξ h hξ
  exact ⟨ζ, hζ⟩

/-- **The original exact lift after connecting.** For arbitrary $F$, a coefficient
ring map and an actual target short exact sequence, a module-valued class at $S_1$
killed by the original target map into $S_2$ lifts through the actual connecting morphism.

Source: derived here.
-/
theorem coefficientExt_exact_lift_after_connecting (n m : ℕ) (h : n + 1 = m)
    (ξ : (F.coefficientExtTargetFunctor θ X m).obj S.X₁)
    (hξ : (F.coefficientExtTargetFunctor θ X m).map S.f ξ = 0) :
    ∃ ζ : (F.coefficientExtTargetFunctor θ X n).obj S.X₃,
      F.coefficientExtConnecting θ X hS n m h ζ = ξ := by
  change (ξ : Ext.{w} (F.obj X) S.X₁ m).comp (Ext.mk₀ S.f) (add_zero m) = 0 at hξ
  obtain ⟨ζ, hζ⟩ := Ext.covariant_sequence_exact₁ (hS := hS) (X := F.obj X) ξ hξ h
  exact ⟨ζ, hζ⟩

variable {X} {X' : C}

/-- **Original source-variable connecting naturality.** For an arbitrary $F$, a
coefficient ring map, an actual target short exact sequence and $f:X'\to X$, its
coefficient-linear source maps intertwine the same original connecting operators.

Source: derived here.
-/
theorem coefficientExtConnecting_source (f : X' ⟶ X) (n m : ℕ) (h : n + 1 = m) :
    F.coefficientExtSourceMap θ n f S.X₃ ≫ F.coefficientExtConnecting θ X' hS n m h =
      F.coefficientExtConnecting θ X hS n m h ≫ F.coefficientExtSourceMap θ m f S.X₁ :=
  F.coefficientExtPostcomp_source θ hS.extClass h f

end CategoryTheory.Functor
