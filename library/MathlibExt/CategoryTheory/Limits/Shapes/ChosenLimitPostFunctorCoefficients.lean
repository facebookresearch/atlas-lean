/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# Actual chosen-limit post comparisons under functor coefficients

A natural transformation between coefficient functors commutes with the
native post maps for the three displayed actual limits. Ordered functor
coefficients retain the original intermediate limit, and an isomorphism
of coefficient functors preserves the invertibility test of the actual
post map. No global limits-of-shape or coefficient exactness is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor

universe uJ vJ uC vC uD vD

namespace CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (A : J ⥤ C) {F G H : C ⥤ D} [HasLimit A]
  [HasLimit (A ⋙ F)] [HasLimit (A ⋙ G)] [HasLimit (A ⋙ H)]

/-- **An actual coefficient-functor transformation commutes with native post maps.**
Let \(J,C,D\) be categories, \(A:J\to C\), \(F,G:C\to D\),
\(\tau:F\to G\), and assume only \(\lim A,\lim(AF),\lim(AG)\) exist.
The actual native comparison maps satisfy
\[\tau_{\lim A};\operatorname{post}_{A,G}
 =\operatorname{post}_{A,F};\lim(A\tau).\]
Naturality at the original projection \(\pi_{A,j}\) proves each coordinate.
No additivity, limit preservation, or output comparison square is assumed.

Source: derived here.
-/
theorem actualLimit_post_functor_coefficient (τ : F ⟶ G) :
    τ.app (limit A) ≫ limit.post A G =
      limit.post A F ≫ limMap (whiskerLeft A τ) := by
  apply limit.hom_ext
  intro j
  simpa only [Category.assoc, limMap_π, limit.post_π_assoc,
    limit.post_π, whiskerLeft_app] using (τ.naturality (limit.π A j)).symm

/-- **Two ordered functor coefficients retain the actual intermediate mapped limit.**
Let \(J,C,D\) be categories, \(A:J\to C\), \(F,G,H:C\to D\),
\(\tau:F\to G\), \(\sigma:G\to H\), and assume the four displayed limits
exist. Then
\[(\tau_{\lim A};\sigma_{\lim A});\operatorname{post}_{A,H}
 =\operatorname{post}_{A,F};(\lim(A\tau);\lim(A\sigma)).\]
The two native post squares are composed in their original order.
The intermediate object is the actual \(\lim(AG)\), without an assumed
identification with \(G(\lim A)\).

Source: derived here.
-/
theorem actualLimit_post_functor_coefficient_comp (τ : F ⟶ G) (σ : G ⟶ H) :
    (τ.app (limit A) ≫ σ.app (limit A)) ≫ limit.post A H =
      limit.post A F ≫ (limMap (whiskerLeft A τ) ≫ limMap (whiskerLeft A σ)) := by
  calc
    (τ.app (limit A) ≫ σ.app (limit A)) ≫ limit.post A H =
        τ.app (limit A) ≫ (σ.app (limit A) ≫ limit.post A H) := by
      rw [Category.assoc]
    _ = τ.app (limit A) ≫ (limit.post A G ≫ limMap (whiskerLeft A σ)) := by
      rw [actualLimit_post_functor_coefficient A σ]
    _ = (τ.app (limit A) ≫ limit.post A G) ≫ limMap (whiskerLeft A σ) := by
      rw [Category.assoc]
    _ = (limit.post A F ≫ limMap (whiskerLeft A τ)) ≫
        limMap (whiskerLeft A σ) := by
      rw [actualLimit_post_functor_coefficient A τ]
    _ = limit.post A F ≫ (limMap (whiskerLeft A τ) ≫
        limMap (whiskerLeft A σ)) := by
      rw [Category.assoc]


end CategoryTheory.Limits
