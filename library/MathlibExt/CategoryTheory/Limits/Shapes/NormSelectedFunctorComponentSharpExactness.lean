/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.NormMappedFunctorIsoObstructions
public import MathlibExt.CategoryTheory.Limits.Shapes.NormSelectedFunctorComponentIsomorphisms

/-!
# Sharp norm obstructions under only the original selected coefficient isomorphisms

The actual chosen-limit map is invertible when the coefficient transformation
is invertible on the original diagram's objects. The global transformation
can fail to be an isomorphism elsewhere. Native positive boundary naturality
then transfers zero obstruction and sharp exactness of both outer norm rows.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor

universe uJ vJ uC vC uD vD

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (A : J ⥤ C) (F G : C ⥤ D) [HasLimit (A ⋙ F)] [HasLimit (A ⋙ G)]
  (θ : A ⟶ A) (τ : F ⟶ G) (d k l : ℕ)

/-- **Selected coefficient isomorphisms transfer sharp actual norm-kernel exactness.**
Let \(C,D\) be abelian, \(A:J\to C\), \(\theta:A\to A\),
\(F,G:C\to D\), \(\tau:F\to G\), and \(d,k,l\in\mathbb N\).
Assume the two mapped limits and only the original component isomorphisms
\(\tau_{A(j)}\). The native kernel row of the two \(\theta F\) norms is
short exact if and only if the \(\theta G\) kernel row is short exact.
The sharp native criterion is applied to the actual transferred boundary;
no global coefficient isomorphism, additive or exact-functor premise is used.

Source: derived here.
-/
theorem actualLimit_selected_components_kernelRow_shortExact_iff
    (hτ : ∀ j : J, IsIso (τ.app (A.obj j))) :
    (normCompositeKernelRow (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)).ShortExact ↔
    (normCompositeKernelRow (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)).ShortExact := by
  rw [normCompositeKernelRow_shortExact_iff, normCompositeKernelRow_shortExact_iff]
  exact actualLimit_selected_components_boundary_zero_iff A F G θ τ d k l hτ

/-- **Selected coefficient isomorphisms transfer sharp actual norm-quotient exactness.**
Let \(C,D\) be abelian, \(A:J\to C\), \(\theta:A\to A\),
\(F,G:C\to D\), \(\tau:F\to G\), and \(d,k,l\in\mathbb N\).
If the two mapped diagram limits exist and each original \(\tau_{A(j)}\)
is invertible, the actual \(\theta F\) quotient norm row is short exact
exactly when the \(\theta G\) quotient norm row is short exact. Native
positive-boundary naturality supplies the obstruction comparison, without
assuming global invertibility, additivity or exactness of either functor.

Source: derived here.
-/
theorem actualLimit_selected_components_cokernelRow_shortExact_iff
    (hτ : ∀ j : J, IsIso (τ.app (A.obj j))) :
    (normCompositeCokernelRow (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)).ShortExact ↔
    (normCompositeCokernelRow (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)).ShortExact := by
  rw [normCompositeCokernelRow_shortExact_iff, normCompositeCokernelRow_shortExact_iff]
  exact actualLimit_selected_components_boundary_zero_iff A F G θ τ d k l hτ

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
