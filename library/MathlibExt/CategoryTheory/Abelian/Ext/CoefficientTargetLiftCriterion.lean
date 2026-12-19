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
# Native coefficient images of original extension boundaries and actual target lifts

The native original class of a short exact sequence, followed by a degree-zero
coefficient map, has zero image under an exact additive coefficient functor
exactly when the actual mapped coefficient map lifts through the mapped
inclusion. Native Ext exactness works without projectivity of the mapped middle
object. Failure of original lifting then identifies a genuine class in the
kernel of the native coefficient Ext map.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {S : ShortComplex C} (hS : S.ShortExact) {Y : C} (f : S.X₁ ⟶ Y)

private lemma extClass_zero_iff_original_lift :
    hS.extClass.comp (Ext.mk₀ f) (add_zero 1) = (0 : Ext.{wC} S.X₃ Y 1) ↔
      ∃ g : S.X₂ ⟶ Y, S.f ≫ g = f := by
  constructor
  · intro hz
    obtain ⟨a, ha⟩ := Ext.contravariant_sequence_exact₁ hS Y (Ext.mk₀ f) (add_zero 1) hz
    obtain ⟨g, hg⟩ := (Ext.mk₀_bijective S.X₂ Y).2 a
    rw [← hg, Ext.mk₀_comp_mk₀] at ha
    exact ⟨g, (Ext.mk₀_bijective S.X₁ Y).1 ha⟩
  · rintro ⟨g, hg⟩
    simpa only [Ext.mk₀_comp_mk₀, hg] using
      (hS.extClass_comp_assoc (Ext.mk₀ g) (h := add_zero 1))

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **The native coefficient image of the original boundary vanishes exactly when the actual
target map lifts.**
Fix abelian $C,D$ with four independent category worlds and native
$\mathrm{HasExt}^{w_C}(C)$, $\mathrm{HasExt}^{w_D}(D)$, an original short exact
$S=(X_1\to^iX_2\to^pX_3)$ with witness $h_S$, $f:X_1\to Y$, and exact additive
$F:C\to D$. The actual class $[S];\operatorname{mk}_0(f)$ satisfies
$\operatorname{Ext}(F)([S];\operatorname{mk}_0(f))=0\iff
\exists g:F(X_2)\to F(Y),\ F(i);g=F(f)$.
The native class/composition characteristics identify the coefficient image;
native degree-zero Ext exactness gives the actual target lift. No fullness,
projectivity of $F(X_2)$, expected lift or Ext comparison is assumed.

Source: derived here. -/
lemma extClass_coefficient_map_zero_iff_target_lift :
    ((hS.extClass.comp (Ext.mk₀ f) (add_zero 1)).mapExactFunctor F :
      Ext.{wD} (F.obj S.X₃) (F.obj Y) 1) = 0 ↔
        ∃ g : F.obj S.X₂ ⟶ F.obj Y, F.map S.f ≫ g = F.map f := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_mk₀]
  exact extClass_zero_iff_original_lift (hS.map_of_exact F) (F.map f)

/-- **An actual target lift without an original lift is exactly a nonzero original boundary lost
by coefficients.**
Fix abelian $C,D$ with independent category and Ext worlds, original short exact
$S=(X_1\to^iX_2\to^pX_3)$ with witness $h_S$, actual $f:X_1\to Y$ and exact additive
$F:C\to D$. The original native boundary $b=[S];\operatorname{mk}_0(f)$ has
$b\ne0$ and $\operatorname{Ext}(F)(b)=0$ if and only if an actual
$g:F(X_2)\to F(Y)$ satisfies $F(i);g=F(f)$ but no original $h:X_2\to Y$ satisfies $i;h=f$.
Both lifting criteria are earned by native Ext exactness; no desired lifting
outcome, coefficient fullness or mapped projectivity is a premise.

Source: derived here. -/
lemma extClass_lost_by_coefficient_iff_target_only_lift :
    (hS.extClass.comp (Ext.mk₀ f) (add_zero 1) : Ext.{wC} S.X₃ Y 1) ≠ 0 ∧
      ((hS.extClass.comp (Ext.mk₀ f) (add_zero 1)).mapExactFunctor F :
        Ext.{wD} (F.obj S.X₃) (F.obj Y) 1) = 0 ↔
      (∃ g : F.obj S.X₂ ⟶ F.obj Y, F.map S.f ≫ g = F.map f) ∧
        ¬ ∃ h : S.X₂ ⟶ Y, S.f ≫ h = f := by
  rw [ne_eq, extClass_zero_iff_original_lift hS f,
    extClass_coefficient_map_zero_iff_target_lift hS f F]
  exact and_comm

end CategoryTheory.ShortComplex.ShortExact
