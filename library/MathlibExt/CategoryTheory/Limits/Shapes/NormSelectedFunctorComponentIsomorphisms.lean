/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.NormPostFunctorCoefficientCubes
public import Mathlib.CategoryTheory.NatIso

/-!
# Coefficient isomorphisms only on the original diagram's objects

The coefficient functors need not be naturally isomorphic on every object.
Only the actual components appearing in the original diagram are required
to be invertible. Those structural components earn the native mapped-limit
isomorphism and all four adjacent norm-row isomorphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor

universe uJ vJ uC vC uD vD

namespace CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (A : J ⥤ C) {F G : C ⥤ D} (τ : F ⟶ G)
  [HasLimit (A ⋙ F)] [HasLimit (A ⋙ G)]

/-- **Invertible selected diagram components earn the actual mapped-limit coefficient.**
Let \(J,C,D\) be categories, \(A:J\to C\), \(F,G:C\to D\), and
\(\tau:F\to G\). Assume only the two actual mapped limits and
\(\tau_{A(j)}\) invertible for every original diagram object \(j\).
Then
\[\lim(A\tau):\lim(AF)\xrightarrow{\sim}\lim(AG).\]
The native component criterion first earns an isomorphism of the actual
mapped diagrams. The native limit-map instance then earns invertibility.
No global isomorphism of \(F,G\), exactness or output isomorphism is assumed.

Source: derived here.
-/
theorem actualLimit_selected_functor_components_isIso
    (hτ : ∀ j : J, IsIso (τ.app (A.obj j))) :
    IsIso (limMap (whiskerLeft A τ)) := by
  letI : ∀ j : J, IsIso ((whiskerLeft A τ).app j) := hτ
  letI : IsIso (whiskerLeft A τ) := NatIso.isIso_of_isIso_app _
  infer_instance

end CategoryTheory.Limits

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (A : J ⥤ C) (F G : C ⥤ D) [HasLimit (A ⋙ F)] [HasLimit (A ⋙ G)]
  (θ : A ⟶ A) (τ : F ⟶ G) (d k l : ℕ)

/-- **Selected original components earn the kernel norm-row isomorphism.**
Let \(J\) be a category, \(C,D\) abelian, \(A:J\to C\),
\(\theta:A\to A\), \(F,G:C\to D\), \(\tau:F\to G\), and
\(d,k,l\in\mathbb N\). Assume only the two mapped diagram limits and
invertibility of every original component \(\tau_{A(j)}\).
The actual map on the kernel row of the two mapped norm pairs is
invertible. Native limit-map invertibility and the existing row criterion
use only these structural components; neither functor need be additive,
exact, limit-preserving, or globally naturally isomorphic to the other.

Source: derived here.
-/
theorem actualLimit_selected_components_kernelRow_isIso
    (hτ : ∀ j : J, IsIso (τ.app (A.obj j))) :
    IsIso (normCompositeKernelRowHom
      (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)
      (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)
      (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ))
      (actualLimit_norm_functor_coefficient A F G θ τ d k)
      (actualLimit_norm_functor_coefficient A F G θ τ (d * k) l)) := by
  letI := actualLimit_selected_functor_components_isIso A τ hτ
  exact normCompositeKernelRowHom_isIso _ _ _ _ _ _ _ _ _

/-- **Selected original components earn the first positive obstruction norm-row isomorphism.**
Let \(J\) be a category, \(C,D\) abelian, \(A:J\to C\),
\(\theta:A\to A\), \(F,G:C\to D\), \(\tau:F\to G\), and
\(d,k,l\in\mathbb N\). Assume only the two mapped diagram limits and
invertibility of every original component \(\tau_{A(j)}\).
The actual map on the first positive obstruction row of the two mapped norm pairs is
invertible. Native limit-map invertibility and the existing row criterion
use only these structural components; neither functor need be additive,
exact, limit-preserving, or globally naturally isomorphic to the other.

Source: derived here.
-/
theorem actualLimit_selected_components_firstObstructionRow_isIso
    (hτ : ∀ j : J, IsIso (τ.app (A.obj j))) :
    IsIso (normCompositeFirstObstructionRowHom
      (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)
      (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)
      (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ))
      (actualLimit_norm_functor_coefficient A F G θ τ d k)
      (actualLimit_norm_functor_coefficient A F G θ τ (d * k) l)) := by
  letI := actualLimit_selected_functor_components_isIso A τ hτ
  exact normCompositeFirstObstructionRowHom_isIso _ _ _ _ _ _ _ _ _

/-- **Selected original components earn the second positive obstruction norm-row isomorphism.**
Let \(J\) be a category, \(C,D\) abelian, \(A:J\to C\),
\(\theta:A\to A\), \(F,G:C\to D\), \(\tau:F\to G\), and
\(d,k,l\in\mathbb N\). Assume only the two mapped diagram limits and
invertibility of every original component \(\tau_{A(j)}\).
The actual map on the second positive obstruction row of the two mapped norm pairs is
invertible. Native limit-map invertibility and the existing row criterion
use only these structural components; neither functor need be additive,
exact, limit-preserving, or globally naturally isomorphic to the other.

Source: derived here.
-/
theorem actualLimit_selected_components_secondObstructionRow_isIso
    (hτ : ∀ j : J, IsIso (τ.app (A.obj j))) :
    IsIso (normCompositeSecondObstructionRowHom
      (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)
      (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)
      (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ))
      (actualLimit_norm_functor_coefficient A F G θ τ d k)
      (actualLimit_norm_functor_coefficient A F G θ τ (d * k) l)) := by
  letI := actualLimit_selected_functor_components_isIso A τ hτ
  exact normCompositeSecondObstructionRowHom_isIso _ _ _ _ _ _ _ _ _

/-- **Selected original components earn the quotient norm-row isomorphism.**
Let \(J\) be a category, \(C,D\) abelian, \(A:J\to C\),
\(\theta:A\to A\), \(F,G:C\to D\), \(\tau:F\to G\), and
\(d,k,l\in\mathbb N\). Assume only the two mapped diagram limits and
invertibility of every original component \(\tau_{A(j)}\).
The actual map on the quotient row of the two mapped norm pairs is
invertible. Native limit-map invertibility and the existing row criterion
use only these structural components; neither functor need be additive,
exact, limit-preserving, or globally naturally isomorphic to the other.

Source: derived here.
-/
theorem actualLimit_selected_components_cokernelRow_isIso
    (hτ : ∀ j : J, IsIso (τ.app (A.obj j))) :
    IsIso (normCompositeCokernelRowHom
      (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)
      (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)
      (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ))
      (actualLimit_norm_functor_coefficient A F G θ τ d k)
      (actualLimit_norm_functor_coefficient A F G θ τ (d * k) l)) := by
  letI := actualLimit_selected_functor_components_isIso A τ hτ
  exact normCompositeCokernelRowHom_isIso _ _ _ _ _ _ _ _ _

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
