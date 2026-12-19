/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.NormPostFunctorCoefficientCubes

/-!
# Ordered coefficient composition on actual mapped norm sequences

Two original functor transformations give an ordered route through the
actual intermediate mapped limit. Native limit projections identify that
composite with the original composed transformation. All four adjacent
norm-row maps retain the same ordered coefficient and positive boundary.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor

universe uJ vJ uC vC uD vD

namespace CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] (A B C' : J ⥤ C)
  [HasLimit A] [HasLimit B] [HasLimit C']

/-- **Two original diagram coefficients compose with only their three actual limits.**
Let \(J,C\) be categories, \(A,B,C':J\to C\) have limits, and
\(\alpha:A\to B\), \(\beta:B\to C'\). Then
\[\lim\alpha;\lim\beta=\lim(\alpha;\beta).\]
The original component composite at each object of \(J\) proves the
native chosen-limit equality. No global limits-of-shape class or
expected composition square is required.

Source: derived here.
-/
theorem actualLimit_diagram_coefficient_comp (α : A ⟶ B) (β : B ⟶ C') :
    limMap α ≫ limMap β = limMap (α ≫ β) := by
  apply limit.hom_ext
  intro j
  simp only [Category.assoc, limMap_π_assoc, limMap_π, NatTrans.comp_app]

end CategoryTheory.Limits

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (A : J ⥤ C) (F G H : C ⥤ D)
  [HasLimit (A ⋙ F)] [HasLimit (A ⋙ G)] [HasLimit (A ⋙ H)]
  (θ : A ⟶ A) (τ : F ⟶ G) (σ : G ⟶ H) (d k l : ℕ)

/-- **Ordered original coefficients compose on the actual kernel norm row.**
Let \(C,D\) be abelian, \(A:J\to C\), \(\theta:A\to A\),
\(F,G,H:C\to D\), \(\tau:F\to G\), \(\sigma:G\to H\), and
\(d,k,l\in\mathbb N\). Assume only the three actual mapped diagram limits.
The kernel norm-row maps satisfy
\[\operatorname{row}(\lim(A\tau));\operatorname{row}(\lim(A\sigma))
 =\operatorname{row}(\lim(A(\tau;\sigma))).\]
Native three-limit composition identifies all three structural coefficients
in the existing ordered row-map law. The intermediate limit is actual,
and no additive, exact, global-isomorphism or output-composition premise is used.

Source: derived here.
-/
theorem actualLimit_functor_coefficient_kernelRow_comp :
    normCompositeKernelRowHom
      (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)
      (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)
      (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ))
      (actualLimit_norm_functor_coefficient A F G θ τ d k)
      (actualLimit_norm_functor_coefficient A F G θ τ (d * k) l) ≫
    normCompositeKernelRowHom
      (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)
      (normMap (limMap (whiskerRight θ H)) d k)
      (normMap (limMap (whiskerRight θ H)) (d * k) l)
      (limMap (whiskerLeft A σ)) (limMap (whiskerLeft A σ)) (limMap (whiskerLeft A σ))
      (actualLimit_norm_functor_coefficient A G H θ σ d k)
      (actualLimit_norm_functor_coefficient A G H θ σ (d * k) l) =
    normCompositeKernelRowHom
      (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)
      (normMap (limMap (whiskerRight θ H)) d k)
      (normMap (limMap (whiskerRight θ H)) (d * k) l)
      (limMap (whiskerLeft A (τ ≫ σ))) (limMap (whiskerLeft A (τ ≫ σ)))
      (limMap (whiskerLeft A (τ ≫ σ)))
      (actualLimit_norm_functor_coefficient A F H θ (τ ≫ σ) d k)
      (actualLimit_norm_functor_coefficient A F H θ (τ ≫ σ) (d * k) l) := by
  rw [normCompositeKernelRowHom_comp]
  rw [actualLimit_diagram_coefficient_comp]
  rfl

/-- **Ordered original coefficients compose on the actual first positive obstruction norm row.**
Let \(C,D\) be abelian, \(A:J\to C\), \(\theta:A\to A\),
\(F,G,H:C\to D\), \(\tau:F\to G\), \(\sigma:G\to H\), and
\(d,k,l\in\mathbb N\). Assume only the three actual mapped diagram limits.
The first positive obstruction norm-row maps satisfy
\[\operatorname{row}(\lim(A\tau));\operatorname{row}(\lim(A\sigma))
 =\operatorname{row}(\lim(A(\tau;\sigma))).\]
Native three-limit composition identifies all three structural coefficients
in the existing ordered row-map law. The intermediate limit is actual,
and no additive, exact, global-isomorphism or output-composition premise is used.

Source: derived here.
-/
theorem actualLimit_functor_coefficient_firstObstructionRow_comp :
    normCompositeFirstObstructionRowHom
      (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)
      (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)
      (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ))
      (actualLimit_norm_functor_coefficient A F G θ τ d k)
      (actualLimit_norm_functor_coefficient A F G θ τ (d * k) l) ≫
    normCompositeFirstObstructionRowHom
      (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)
      (normMap (limMap (whiskerRight θ H)) d k)
      (normMap (limMap (whiskerRight θ H)) (d * k) l)
      (limMap (whiskerLeft A σ)) (limMap (whiskerLeft A σ)) (limMap (whiskerLeft A σ))
      (actualLimit_norm_functor_coefficient A G H θ σ d k)
      (actualLimit_norm_functor_coefficient A G H θ σ (d * k) l) =
    normCompositeFirstObstructionRowHom
      (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)
      (normMap (limMap (whiskerRight θ H)) d k)
      (normMap (limMap (whiskerRight θ H)) (d * k) l)
      (limMap (whiskerLeft A (τ ≫ σ))) (limMap (whiskerLeft A (τ ≫ σ)))
      (limMap (whiskerLeft A (τ ≫ σ)))
      (actualLimit_norm_functor_coefficient A F H θ (τ ≫ σ) d k)
      (actualLimit_norm_functor_coefficient A F H θ (τ ≫ σ) (d * k) l) := by
  rw [normCompositeFirstObstructionRowHom_comp]
  rw [actualLimit_diagram_coefficient_comp]
  rfl

/-- **Ordered original coefficients compose on the actual second positive obstruction norm row.**
Let \(C,D\) be abelian, \(A:J\to C\), \(\theta:A\to A\),
\(F,G,H:C\to D\), \(\tau:F\to G\), \(\sigma:G\to H\), and
\(d,k,l\in\mathbb N\). Assume only the three actual mapped diagram limits.
The second positive obstruction norm-row maps satisfy
\[\operatorname{row}(\lim(A\tau));\operatorname{row}(\lim(A\sigma))
 =\operatorname{row}(\lim(A(\tau;\sigma))).\]
Native three-limit composition identifies all three structural coefficients
in the existing ordered row-map law. The intermediate limit is actual,
and no additive, exact, global-isomorphism or output-composition premise is used.

Source: derived here.
-/
theorem actualLimit_functor_coefficient_secondObstructionRow_comp :
    normCompositeSecondObstructionRowHom
      (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)
      (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)
      (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ))
      (actualLimit_norm_functor_coefficient A F G θ τ d k)
      (actualLimit_norm_functor_coefficient A F G θ τ (d * k) l) ≫
    normCompositeSecondObstructionRowHom
      (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)
      (normMap (limMap (whiskerRight θ H)) d k)
      (normMap (limMap (whiskerRight θ H)) (d * k) l)
      (limMap (whiskerLeft A σ)) (limMap (whiskerLeft A σ)) (limMap (whiskerLeft A σ))
      (actualLimit_norm_functor_coefficient A G H θ σ d k)
      (actualLimit_norm_functor_coefficient A G H θ σ (d * k) l) =
    normCompositeSecondObstructionRowHom
      (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)
      (normMap (limMap (whiskerRight θ H)) d k)
      (normMap (limMap (whiskerRight θ H)) (d * k) l)
      (limMap (whiskerLeft A (τ ≫ σ))) (limMap (whiskerLeft A (τ ≫ σ)))
      (limMap (whiskerLeft A (τ ≫ σ)))
      (actualLimit_norm_functor_coefficient A F H θ (τ ≫ σ) d k)
      (actualLimit_norm_functor_coefficient A F H θ (τ ≫ σ) (d * k) l) := by
  rw [normCompositeSecondObstructionRowHom_comp]
  rw [actualLimit_diagram_coefficient_comp]
  rfl

/-- **Ordered original coefficients compose on the actual quotient norm row.**
Let \(C,D\) be abelian, \(A:J\to C\), \(\theta:A\to A\),
\(F,G,H:C\to D\), \(\tau:F\to G\), \(\sigma:G\to H\), and
\(d,k,l\in\mathbb N\). Assume only the three actual mapped diagram limits.
The quotient norm-row maps satisfy
\[\operatorname{row}(\lim(A\tau));\operatorname{row}(\lim(A\sigma))
 =\operatorname{row}(\lim(A(\tau;\sigma))).\]
Native three-limit composition identifies all three structural coefficients
in the existing ordered row-map law. The intermediate limit is actual,
and no additive, exact, global-isomorphism or output-composition premise is used.

Source: derived here.
-/
theorem actualLimit_functor_coefficient_cokernelRow_comp :
    normCompositeCokernelRowHom
      (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)
      (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)
      (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ))
      (actualLimit_norm_functor_coefficient A F G θ τ d k)
      (actualLimit_norm_functor_coefficient A F G θ τ (d * k) l) ≫
    normCompositeCokernelRowHom
      (normMap (limMap (whiskerRight θ G)) d k)
      (normMap (limMap (whiskerRight θ G)) (d * k) l)
      (normMap (limMap (whiskerRight θ H)) d k)
      (normMap (limMap (whiskerRight θ H)) (d * k) l)
      (limMap (whiskerLeft A σ)) (limMap (whiskerLeft A σ)) (limMap (whiskerLeft A σ))
      (actualLimit_norm_functor_coefficient A G H θ σ d k)
      (actualLimit_norm_functor_coefficient A G H θ σ (d * k) l) =
    normCompositeCokernelRowHom
      (normMap (limMap (whiskerRight θ F)) d k)
      (normMap (limMap (whiskerRight θ F)) (d * k) l)
      (normMap (limMap (whiskerRight θ H)) d k)
      (normMap (limMap (whiskerRight θ H)) (d * k) l)
      (limMap (whiskerLeft A (τ ≫ σ))) (limMap (whiskerLeft A (τ ≫ σ)))
      (limMap (whiskerLeft A (τ ≫ σ)))
      (actualLimit_norm_functor_coefficient A F H θ (τ ≫ σ) d k)
      (actualLimit_norm_functor_coefficient A F H θ (τ ≫ σ) (d * k) l) := by
  rw [normCompositeCokernelRowHom_comp]
  rw [actualLimit_diagram_coefficient_comp]
  rfl

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
