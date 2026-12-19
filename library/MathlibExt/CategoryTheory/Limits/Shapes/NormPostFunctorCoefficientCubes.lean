/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ChosenLimitPostFunctorCoefficients
public import MathlibExt.CategoryTheory.Limits.Shapes.ChosenLimitNormPrePostCoefficientCubes
public import MathlibExt.CategoryTheory.Limits.Shapes.ChosenLimitNormReindexCoefficientSquares
public import MathlibExt.CategoryTheory.Abelian.NormCompositionSequenceCoefficientComposition

/-!
# Actual norm-sequence post maps under coefficient-functor transformations

The three actual limits provide native post coefficients. An original
transformation between additive coefficient functors gives the coefficient
cube for all four adjacent norm rows. Actual mapped diagram limits remain
distinct from functor images of the original limit throughout.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor

universe uJ vJ uC vC uD vD

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (A : J ⥤ C) (F G : C ⥤ D) [F.Additive] [G.Additive]
  [HasLimit A] [HasLimit (A ⋙ F)] [HasLimit (A ⋙ G)]
  (θ : A ⟶ A) (τ : F ⟶ G) (d k l : ℕ)

/-- **The original coefficient-functor transformation intertwines mapped endomorphisms.**
Let \(J,C,D\) be categories, \(A:J\to C\), \(\theta:A\to A\),
\(F,G:C\to D\), and \(\tau:F\to G\). Then
\[(\theta F);(A\tau)=(A\tau);(\theta G).\]
At each original object, this is naturality of \(\tau\) at \(\theta_j\).
No limit, additive, exact or intended endomorphism-square premise is required.

Source: derived here.
-/
theorem originalEndomorphism_functor_coefficient :
    whiskerRight θ F ≫ whiskerLeft A τ = whiskerLeft A τ ≫ whiskerRight θ G := by
  apply NatTrans.ext
  funext j
  simpa only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app] using
    τ.naturality (θ.app j)

/-- **The actual limit norms inherit the coefficient-functor transformation.**
Let \(C,D\) be abelian, \(A:J\to C\), \(\theta:A\to A\),
\(F,G:C\to D\), \(\tau:F\to G\), and \(d,k\in\mathbb N\).
Assume the two actual mapped diagrams have limits. Then
\[N_d^k(\lim(\theta F));\lim(A\tau)
 =\lim(A\tau);N_d^k(\lim(\theta G)).\]
The original component naturality earns the two-limit intertwiner and its
finite norm square. No expected norm or post comparison is assumed.

Source: derived here.
-/
theorem actualLimit_norm_functor_coefficient :
    normMap (limMap (whiskerRight θ F)) d k ≫ limMap (whiskerLeft A τ) =
      limMap (whiskerLeft A τ) ≫ normMap (limMap (whiskerRight θ G)) d k :=
  actualLimit_norm_intertwiner (whiskerRight θ F) (whiskerRight θ G)
    (whiskerLeft A τ) (originalEndomorphism_functor_coefficient A F G θ τ) d k

/-- **Actual post transport is natural on the kernel norm row.**
Let \(J\) be a category, \(C,D\) abelian, \(A:J\to C\),
\(\theta:A\to A\), \(F,G:C\to D\) additive, \(\tau:F\to G\), and
\(d,k,l\in\mathbb N\). Assume only the original and two mapped diagram limits.
For \(a=N_d^k(\lim\theta)\), \(b=N_{dk}^l(\lim\theta)\), the two
ordered kernel row routes satisfy
\[\operatorname{row}(\tau_{\lim A});\operatorname{row}(\operatorname{post}_G)
 =\operatorname{row}(\operatorname{post}_F);\operatorname{row}(\lim(A\tau)).\]
The actual post coefficient square identifies the three structural
coefficients in native row-map composition. Its targets are the actual
mapped limits, with no exactness, preservation or expected cube premise.

Source: derived here.
-/
theorem actualLimit_post_kernelRow_functor_coefficient :
    normCompositeKernelRowHom
        (F.map (normMap (limMap θ) d k)) (F.map (normMap (limMap θ) (d * k) l))
        (G.map (normMap (limMap θ) d k)) (G.map (normMap (limMap θ) (d * k) l))
        (τ.app (limit A)) (τ.app (limit A)) (τ.app (limit A))
        (τ.naturality (normMap (limMap θ) d k))
        (τ.naturality (normMap (limMap θ) (d * k) l)) ≫
      normCompositeKernelRowHom
        (G.map (normMap (limMap θ) d k)) (G.map (normMap (limMap θ) (d * k) l))
        (normMap (limMap (whiskerRight θ G)) d k)
        (normMap (limMap (whiskerRight θ G)) (d * k) l)
        (limit.post A G) (limit.post A G) (limit.post A G)
        (actualLimit_post_norm_square A G θ d k)
        (actualLimit_post_norm_square A G θ (d * k) l) =
    normCompositeKernelRowHom
        (F.map (normMap (limMap θ) d k)) (F.map (normMap (limMap θ) (d * k) l))
        (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l)
        (limit.post A F) (limit.post A F) (limit.post A F)
        (actualLimit_post_norm_square A F θ d k)
        (actualLimit_post_norm_square A F θ (d * k) l) ≫
      normCompositeKernelRowHom
        (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l)
        (normMap (limMap (whiskerRight θ G)) d k)
        (normMap (limMap (whiskerRight θ G)) (d * k) l)
        (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ))
        (actualLimit_norm_functor_coefficient A F G θ τ d k)
        (actualLimit_norm_functor_coefficient A F G θ τ (d * k) l) := by
  rw [normCompositeKernelRowHom_comp, normCompositeKernelRowHom_comp]
  rw [actualLimit_post_functor_coefficient A τ]

/-- **Actual post transport is natural on the first positive obstruction norm row.**
Let \(J\) be a category, \(C,D\) abelian, \(A:J\to C\),
\(\theta:A\to A\), \(F,G:C\to D\) additive, \(\tau:F\to G\), and
\(d,k,l\in\mathbb N\). Assume only the original and two mapped diagram limits.
For \(a=N_d^k(\lim\theta)\), \(b=N_{dk}^l(\lim\theta)\), the two
ordered first positive obstruction row routes satisfy
\[\operatorname{row}(\tau_{\lim A});\operatorname{row}(\operatorname{post}_G)
 =\operatorname{row}(\operatorname{post}_F);\operatorname{row}(\lim(A\tau)).\]
The actual post coefficient square identifies the three structural
coefficients in native row-map composition. Its targets are the actual
mapped limits, with no exactness, preservation or expected cube premise.

Source: derived here.
-/
theorem actualLimit_post_firstObstructionRow_functor_coefficient :
    normCompositeFirstObstructionRowHom
        (F.map (normMap (limMap θ) d k)) (F.map (normMap (limMap θ) (d * k) l))
        (G.map (normMap (limMap θ) d k)) (G.map (normMap (limMap θ) (d * k) l))
        (τ.app (limit A)) (τ.app (limit A)) (τ.app (limit A))
        (τ.naturality (normMap (limMap θ) d k))
        (τ.naturality (normMap (limMap θ) (d * k) l)) ≫
      normCompositeFirstObstructionRowHom
        (G.map (normMap (limMap θ) d k)) (G.map (normMap (limMap θ) (d * k) l))
        (normMap (limMap (whiskerRight θ G)) d k)
        (normMap (limMap (whiskerRight θ G)) (d * k) l)
        (limit.post A G) (limit.post A G) (limit.post A G)
        (actualLimit_post_norm_square A G θ d k)
        (actualLimit_post_norm_square A G θ (d * k) l) =
    normCompositeFirstObstructionRowHom
        (F.map (normMap (limMap θ) d k)) (F.map (normMap (limMap θ) (d * k) l))
        (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l)
        (limit.post A F) (limit.post A F) (limit.post A F)
        (actualLimit_post_norm_square A F θ d k)
        (actualLimit_post_norm_square A F θ (d * k) l) ≫
      normCompositeFirstObstructionRowHom
        (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l)
        (normMap (limMap (whiskerRight θ G)) d k)
        (normMap (limMap (whiskerRight θ G)) (d * k) l)
        (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ))
        (actualLimit_norm_functor_coefficient A F G θ τ d k)
        (actualLimit_norm_functor_coefficient A F G θ τ (d * k) l) := by
  rw [normCompositeFirstObstructionRowHom_comp, normCompositeFirstObstructionRowHom_comp]
  rw [actualLimit_post_functor_coefficient A τ]

/-- **Actual post transport is natural on the second positive obstruction norm row.**
Let \(J\) be a category, \(C,D\) abelian, \(A:J\to C\),
\(\theta:A\to A\), \(F,G:C\to D\) additive, \(\tau:F\to G\), and
\(d,k,l\in\mathbb N\). Assume only the original and two mapped diagram limits.
For \(a=N_d^k(\lim\theta)\), \(b=N_{dk}^l(\lim\theta)\), the two
ordered second positive obstruction row routes satisfy
\[\operatorname{row}(\tau_{\lim A});\operatorname{row}(\operatorname{post}_G)
 =\operatorname{row}(\operatorname{post}_F);\operatorname{row}(\lim(A\tau)).\]
The actual post coefficient square identifies the three structural
coefficients in native row-map composition. Its targets are the actual
mapped limits, with no exactness, preservation or expected cube premise.

Source: derived here.
-/
theorem actualLimit_post_secondObstructionRow_functor_coefficient :
    normCompositeSecondObstructionRowHom
        (F.map (normMap (limMap θ) d k)) (F.map (normMap (limMap θ) (d * k) l))
        (G.map (normMap (limMap θ) d k)) (G.map (normMap (limMap θ) (d * k) l))
        (τ.app (limit A)) (τ.app (limit A)) (τ.app (limit A))
        (τ.naturality (normMap (limMap θ) d k))
        (τ.naturality (normMap (limMap θ) (d * k) l)) ≫
      normCompositeSecondObstructionRowHom
        (G.map (normMap (limMap θ) d k)) (G.map (normMap (limMap θ) (d * k) l))
        (normMap (limMap (whiskerRight θ G)) d k)
        (normMap (limMap (whiskerRight θ G)) (d * k) l)
        (limit.post A G) (limit.post A G) (limit.post A G)
        (actualLimit_post_norm_square A G θ d k)
        (actualLimit_post_norm_square A G θ (d * k) l) =
    normCompositeSecondObstructionRowHom
        (F.map (normMap (limMap θ) d k)) (F.map (normMap (limMap θ) (d * k) l))
        (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l)
        (limit.post A F) (limit.post A F) (limit.post A F)
        (actualLimit_post_norm_square A F θ d k)
        (actualLimit_post_norm_square A F θ (d * k) l) ≫
      normCompositeSecondObstructionRowHom
        (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l)
        (normMap (limMap (whiskerRight θ G)) d k)
        (normMap (limMap (whiskerRight θ G)) (d * k) l)
        (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ))
        (actualLimit_norm_functor_coefficient A F G θ τ d k)
        (actualLimit_norm_functor_coefficient A F G θ τ (d * k) l) := by
  rw [normCompositeSecondObstructionRowHom_comp, normCompositeSecondObstructionRowHom_comp]
  rw [actualLimit_post_functor_coefficient A τ]

/-- **Actual post transport is natural on the quotient norm row.**
Let \(J\) be a category, \(C,D\) abelian, \(A:J\to C\),
\(\theta:A\to A\), \(F,G:C\to D\) additive, \(\tau:F\to G\), and
\(d,k,l\in\mathbb N\). Assume only the original and two mapped diagram limits.
For \(a=N_d^k(\lim\theta)\), \(b=N_{dk}^l(\lim\theta)\), the two
ordered quotient row routes satisfy
\[\operatorname{row}(\tau_{\lim A});\operatorname{row}(\operatorname{post}_G)
 =\operatorname{row}(\operatorname{post}_F);\operatorname{row}(\lim(A\tau)).\]
The actual post coefficient square identifies the three structural
coefficients in native row-map composition. Its targets are the actual
mapped limits, with no exactness, preservation or expected cube premise.

Source: derived here.
-/
theorem actualLimit_post_cokernelRow_functor_coefficient :
    normCompositeCokernelRowHom
        (F.map (normMap (limMap θ) d k)) (F.map (normMap (limMap θ) (d * k) l))
        (G.map (normMap (limMap θ) d k)) (G.map (normMap (limMap θ) (d * k) l))
        (τ.app (limit A)) (τ.app (limit A)) (τ.app (limit A))
        (τ.naturality (normMap (limMap θ) d k))
        (τ.naturality (normMap (limMap θ) (d * k) l)) ≫
      normCompositeCokernelRowHom
        (G.map (normMap (limMap θ) d k)) (G.map (normMap (limMap θ) (d * k) l))
        (normMap (limMap (whiskerRight θ G)) d k)
        (normMap (limMap (whiskerRight θ G)) (d * k) l)
        (limit.post A G) (limit.post A G) (limit.post A G)
        (actualLimit_post_norm_square A G θ d k)
        (actualLimit_post_norm_square A G θ (d * k) l) =
    normCompositeCokernelRowHom
        (F.map (normMap (limMap θ) d k)) (F.map (normMap (limMap θ) (d * k) l))
        (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l)
        (limit.post A F) (limit.post A F) (limit.post A F)
        (actualLimit_post_norm_square A F θ d k)
        (actualLimit_post_norm_square A F θ (d * k) l) ≫
      normCompositeCokernelRowHom
        (normMap (limMap (whiskerRight θ F)) d k)
        (normMap (limMap (whiskerRight θ F)) (d * k) l)
        (normMap (limMap (whiskerRight θ G)) d k)
        (normMap (limMap (whiskerRight θ G)) (d * k) l)
        (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ)) (limMap (whiskerLeft A τ))
        (actualLimit_norm_functor_coefficient A F G θ τ d k)
        (actualLimit_norm_functor_coefficient A F G θ τ (d * k) l) := by
  rw [normCompositeCokernelRowHom_comp, normCompositeCokernelRowHom_comp]
  rw [actualLimit_post_functor_coefficient A τ]

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
