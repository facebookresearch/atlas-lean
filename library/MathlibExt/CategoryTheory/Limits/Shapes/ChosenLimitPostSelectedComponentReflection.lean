/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ChosenLimitPostFunctorCoefficients
public import MathlibExt.CategoryTheory.Limits.Shapes.NormSelectedFunctorComponentIsomorphisms

/-!
# Selected-component reflection of actual limit-post invertibility

A coefficient transformation need not be globally invertible. Its component
at the actual original limit and the original diagram's components suffice.
Those structural maps make both sides of the native post square invertible
coefficients and transfer the actual post-map test between the two functors.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor

universe uJ vJ uC vC uD vD

namespace CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (A : J ⥤ C) {F G : C ⥤ D} (τ : F ⟶ G)
  [HasLimit A] [HasLimit (A ⋙ F)] [HasLimit (A ⋙ G)]

/-- **Selected structural coefficients transfer the actual limit-post test.**
Let \(J,C,D\) be categories, \(A:J\to C\), \(F,G:C\to D\),
\(\tau:F\to G\), and assume the original and two mapped limits exist.
If \(\tau_{\lim A}\) and each original \(\tau_{A(j)}\) are invertible, then
\[\operatorname{post}_{A,F}\text{ is invertible}
 \Longleftrightarrow\operatorname{post}_{A,G}\text{ is invertible}.\]
The original component hypotheses earn invertibility of \(\lim(A\tau)\).
Those two structural coefficients cancel in the actual post square,
with no global natural isomorphism or exactness premise.

Source: derived here.
-/
theorem actualLimit_post_selected_components_isIso_iff
    (hτ : ∀ j : J, IsIso (τ.app (A.obj j))) [IsIso (τ.app (limit A))] :
    IsIso (limit.post A F) ↔ IsIso (limit.post A G) := by
  letI := actualLimit_selected_functor_components_isIso A τ hτ
  constructor
  · intro h
    letI := h
    letI : IsIso (τ.app (limit A) ≫ limit.post A G) := by
      rw [actualLimit_post_functor_coefficient A τ]
      infer_instance
    exact IsIso.of_isIso_comp_left (τ.app (limit A)) (limit.post A G)
  · intro h
    letI := h
    letI : IsIso (limit.post A F ≫ limMap (whiskerLeft A τ)) := by
      rw [← actualLimit_post_functor_coefficient A τ]
      infer_instance
    exact IsIso.of_isIso_comp_right (limit.post A F) (limMap (whiskerLeft A τ))

/-- **Invertibility of one actual post map determines the limit-object coefficient.**
Let \(J,C,D\) be categories, \(A:J\to C\), \(F,G:C\to D\),
\(\tau:F\to G\), with the three actual limits existing.
Assume only that every original \(\tau_{A(j)}\) is invertible and
\(\operatorname{post}_{A,F}\) is invertible. Then
\[\tau_{\lim A}\text{ is invertible}
 \Longleftrightarrow\operatorname{post}_{A,G}\text{ is invertible}.\]
The selected diagram coefficients earn invertibility of the mapped-limit
coefficient. The native post square then makes the two remaining actual
morphisms equivalent tests; no expected limit model or global functor
isomorphism is assumed.

Source: derived here.
-/
theorem actualLimit_post_selected_components_limit_app_isIso_iff
    (hτ : ∀ j : J, IsIso (τ.app (A.obj j))) [IsIso (limit.post A F)] :
    IsIso (τ.app (limit A)) ↔ IsIso (limit.post A G) := by
  letI := actualLimit_selected_functor_components_isIso A τ hτ
  constructor
  · intro h
    letI := h
    exact (actualLimit_post_selected_components_isIso_iff A τ hτ).1 inferInstance
  · intro h
    letI := h
    letI : IsIso (τ.app (limit A) ≫ limit.post A G) := by
      rw [actualLimit_post_functor_coefficient A τ]
      infer_instance
    exact IsIso.of_isIso_comp_right (τ.app (limit A)) (limit.post A G)

/-- **An isomorphism of coefficient functors preserves the actual post-map test.**
Let \(J,C,D\) be categories, \(A:J\to C\), \(F,G:C\to D\), and
\(\tau:F\to G\) be an actual natural isomorphism. Assume the original and
two mapped diagram limits exist. Then
\[\operatorname{post}_{A,F}\text{ is invertible}
 \quad\Longleftrightarrow\quad
 \operatorname{post}_{A,G}\text{ is invertible}.\]
The proved post square has the invertible structural coefficients
\(\tau_{\lim A}\) and \(\lim(A\tau)\). Cancelling those actual coefficients
gives the equivalence; no expected limit model or exact-functor premise is used.

Source: derived here.
-/
theorem actualLimit_post_functor_coefficient_isIso_iff (τ : F ⟶ G) [IsIso τ] :
    IsIso (limit.post A F) ↔ IsIso (limit.post A G) :=
  actualLimit_post_selected_components_isIso_iff A τ (fun j => inferInstance)

end CategoryTheory.Limits
