/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.NormPostFunctorCoefficientCubes

/-!
# Actual mapped norm maps depend only on the original selected components

Two transformations between coefficient functors can differ away from
the original diagram. Equality of their components on the diagram earns
equality of the actual mapped-limit maps and all adjacent norm-row maps.
The native original maps are retained; global equality of transformations
or expected row-comparison equations are not inputs.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor

universe uJ vJ uC vC uD vD

namespace CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (A : J ⥤ C) {F G : C ⥤ D} (τ σ : F ⟶ G)
  [HasLimit (A ⋙ F)] [HasLimit (A ⋙ G)]

/-- **The actual mapped-limit coefficient uses only original selected components.**
Let \(J,C,D\) be categories, \(A:J\to C\), \(F,G:C\to D\), and
\(\tau,\sigma:F\to G\). Assume only the two actual mapped limits and
\(\tau_{A(j)}=\sigma_{A(j)}\) for every original diagram object \(j\).
Then \(\lim(A\tau)=\lim(A\sigma)\). Native projections retain exactly these
selected components, without requiring global equality of the transformations.

Source: derived here.
-/
theorem actualLimit_selected_component_eq
    (h : ∀ j : J, τ.app (A.obj j) = σ.app (A.obj j)) :
    limMap (whiskerLeft A τ) = limMap (whiskerLeft A σ) := by
  apply limit.hom_ext
  intro j
  simp only [limMap_π, whiskerLeft_app, h j]

end CategoryTheory.Limits

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (A : J ⥤ C) (F G : C ⥤ D) [HasLimit (A ⋙ F)] [HasLimit (A ⋙ G)]
  (θ : A ⟶ A) (τ σ : F ⟶ G) (d k l : ℕ)

/-- **The actual kernel norm-row map uses only original selected components.**
Let \(C,D\) be abelian, \(A:J\to C\), \(\theta:A\to A\),
\(F,G:C\to D\), \(\tau,\sigma:F\to G\), and \(d,k,l\in\mathbb N\).
Assume the two mapped limits and equality \(\tau_{A(j)}=\sigma_{A(j)}\)
on every original diagram object. The two constructed kernel norm-row
maps agree. Equality of the actual native limit coefficients supplies
all three structural coordinates; no global coefficient equality, exactness
or expected output-map hypothesis is needed.

Source: derived here.
-/
theorem actualLimit_selected_component_eq_kernelRow
    (h : ∀ j : J, τ.app (A.obj j) = σ.app (A.obj j)) :
    normCompositeKernelRowHom
      (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)
      (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)
      (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ))
      (actualLimit_norm_functor_coefficient A F G θ τ d k)
      (actualLimit_norm_functor_coefficient A F G θ τ (d * k) l) =
    normCompositeKernelRowHom
      (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)
      (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)
      (limMap (whiskerLeft A σ)) (limMap (whiskerLeft A σ)) (limMap (whiskerLeft A σ))
      (actualLimit_norm_functor_coefficient A F G θ σ d k)
      (actualLimit_norm_functor_coefficient A F G θ σ (d * k) l) := by
  rw [actualLimit_selected_component_eq A τ σ h]

/-- **The actual first positive obstruction norm-row map uses only original selected components.**
Let \(C,D\) be abelian, \(A:J\to C\), \(\theta:A\to A\),
\(F,G:C\to D\), \(\tau,\sigma:F\to G\), and \(d,k,l\in\mathbb N\).
Assume the two mapped limits and equality \(\tau_{A(j)}=\sigma_{A(j)}\)
on every original diagram object. The two constructed first positive obstruction norm-row
maps agree. Equality of the actual native limit coefficients supplies
all three structural coordinates; no global coefficient equality, exactness
or expected output-map hypothesis is needed.

Source: derived here.
-/
theorem actualLimit_selected_component_eq_firstObstructionRow
    (h : ∀ j : J, τ.app (A.obj j) = σ.app (A.obj j)) :
    normCompositeFirstObstructionRowHom
      (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)
      (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)
      (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ))
      (actualLimit_norm_functor_coefficient A F G θ τ d k)
      (actualLimit_norm_functor_coefficient A F G θ τ (d * k) l) =
    normCompositeFirstObstructionRowHom
      (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)
      (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)
      (limMap (whiskerLeft A σ)) (limMap (whiskerLeft A σ)) (limMap (whiskerLeft A σ))
      (actualLimit_norm_functor_coefficient A F G θ σ d k)
      (actualLimit_norm_functor_coefficient A F G θ σ (d * k) l) := by
  rw [actualLimit_selected_component_eq A τ σ h]

/-- **The actual second positive obstruction norm-row map uses only original selected components.**
Let \(C,D\) be abelian, \(A:J\to C\), \(\theta:A\to A\),
\(F,G:C\to D\), \(\tau,\sigma:F\to G\), and \(d,k,l\in\mathbb N\).
Assume the two mapped limits and equality \(\tau_{A(j)}=\sigma_{A(j)}\)
on every original diagram object. The two constructed second positive obstruction norm-row
maps agree. Equality of the actual native limit coefficients supplies
all three structural coordinates; no global coefficient equality, exactness
or expected output-map hypothesis is needed.

Source: derived here.
-/
theorem actualLimit_selected_component_eq_secondObstructionRow
    (h : ∀ j : J, τ.app (A.obj j) = σ.app (A.obj j)) :
    normCompositeSecondObstructionRowHom
      (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)
      (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)
      (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ))
      (actualLimit_norm_functor_coefficient A F G θ τ d k)
      (actualLimit_norm_functor_coefficient A F G θ τ (d * k) l) =
    normCompositeSecondObstructionRowHom
      (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)
      (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)
      (limMap (whiskerLeft A σ)) (limMap (whiskerLeft A σ)) (limMap (whiskerLeft A σ))
      (actualLimit_norm_functor_coefficient A F G θ σ d k)
      (actualLimit_norm_functor_coefficient A F G θ σ (d * k) l) := by
  rw [actualLimit_selected_component_eq A τ σ h]

/-- **The actual quotient norm-row map uses only original selected components.**
Let \(C,D\) be abelian, \(A:J\to C\), \(\theta:A\to A\),
\(F,G:C\to D\), \(\tau,\sigma:F\to G\), and \(d,k,l\in\mathbb N\).
Assume the two mapped limits and equality \(\tau_{A(j)}=\sigma_{A(j)}\)
on every original diagram object. The two constructed quotient norm-row
maps agree. Equality of the actual native limit coefficients supplies
all three structural coordinates; no global coefficient equality, exactness
or expected output-map hypothesis is needed.

Source: derived here.
-/
theorem actualLimit_selected_component_eq_cokernelRow
    (h : ∀ j : J, τ.app (A.obj j) = σ.app (A.obj j)) :
    normCompositeCokernelRowHom
      (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)
      (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)
      (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ))
      (actualLimit_norm_functor_coefficient A F G θ τ d k)
      (actualLimit_norm_functor_coefficient A F G θ τ (d * k) l) =
    normCompositeCokernelRowHom
      (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)
      (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)
      (limMap (whiskerLeft A σ)) (limMap (whiskerLeft A σ)) (limMap (whiskerLeft A σ))
      (actualLimit_norm_functor_coefficient A F G θ σ d k)
      (actualLimit_norm_functor_coefficient A F G θ σ (d * k) l) := by
  rw [actualLimit_selected_component_eq A τ σ h]

/-- **Selected-component equality retains the actual positive boundary coefficient.**
Let \(C,D\) be abelian, \(A:J\to C\), \(\theta:A\to A\),
\(F,G:C\to D\), \(\tau,\sigma:F\to G\), and \(d,k,l\in\mathbb N\).
Assume the two mapped limits and equality of \(\tau_{A(j)},\sigma_{A(j)}\)
for every original diagram object. The induced maps on the cokernel of
\(N_d^k(\lim(\theta F))\) agree, so composing the original positive boundary
with either coefficient gives the same actual result. No equality of the
global transformations or expected boundary square is assumed.

Source: derived here.
-/
theorem actualLimit_selected_component_eq_boundary_coefficient
    (h : ∀ j : J, τ.app (A.obj j) = σ.app (A.obj j)) :
    normCompositeBoundary (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l) ≫
      cokernel.map (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ G)) d k)
        (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ))
        (actualLimit_norm_functor_coefficient A F G θ τ d k) =
    normCompositeBoundary (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l) ≫
      cokernel.map (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ G)) d k)
        (limMap (whiskerLeft A σ)) (limMap (whiskerLeft A σ))
        (actualLimit_norm_functor_coefficient A F G θ σ d k) := by
  rw [actualLimit_selected_component_eq A τ σ h]

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
