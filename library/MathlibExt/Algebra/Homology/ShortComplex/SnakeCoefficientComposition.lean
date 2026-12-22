/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SnakeCoefficientConnecting

/-!
# Composition of raw snake coefficient comparisons

Applying two additive coefficient functors successively gives the same
coefficient snake diagram as applying their composite. The raw kernel
comparison is the image of the first comparison followed by the second;
the raw cokernel comparison has the reverse order. Their universal
property equations also expand the connecting comparison into its two
successive coefficient stages.

The functors need not preserve kernels or cokernels. Each coefficient
diagram recomputes those objects, and the original row splittings supply
the exactness of its two middle rows.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD uE vE

namespace CategoryTheory.ShortComplex.SnakeInput

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (S : SnakeInput C) (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

/-- Successive coefficient images equal the image under the composite functor.

\(\operatorname{Snake}(G(F(S)))=\operatorname{Snake}((F\star G)(S))\).

Source: derived here. -/
theorem coefficientImage_comp (s : S.L₁.Splitting) (t : S.L₂.Splitting) :
    (S.coefficientImage F s t).coefficientImage G (s.map F) (t.map F) =
      S.coefficientImage (F ⋙ G) s t := rfl

/-- The composite kernel comparison factors through the second-stage kernel comparison.

\(\kappa_{GF}=G(\kappa_F)\star\kappa_G^F\).

Source: derived here. -/
theorem coefficientKernelComparison_comp (s : S.L₁.Splitting) (t : S.L₂.Splitting) :
    S.coefficientKernelComparison (F ⋙ G) =
      G.mapShortComplex.map (S.coefficientKernelComparison F) ≫
        (S.coefficientImage F s t).coefficientKernelComparison G := by
  apply (cancel_mono (kernel.ι ((F ⋙ G).mapShortComplex.map S.v₁₂))).1
  simp only [coefficientKernelComparison, Category.assoc, kernel.lift_ι]
  rw [← G.mapShortComplex.map_comp, kernel.lift_ι]

/-- The composite cokernel comparison factors through the second-stage cokernel comparison.

\(\zeta_{GF}=\zeta_G^F\star G(\zeta_F)\).

Source: derived here. -/
theorem coefficientCokernelComparison_comp (s : S.L₁.Splitting) (t : S.L₂.Splitting) :
    S.coefficientCokernelComparison (F ⋙ G) =
      (S.coefficientImage F s t).coefficientCokernelComparison G ≫
        G.mapShortComplex.map (S.coefficientCokernelComparison F) := by
  apply (cancel_epi (cokernel.π ((F ⋙ G).mapShortComplex.map S.v₁₂))).1
  simp only [coefficientCokernelComparison, Category.assoc,
    cokernel.π_desc, cokernel.π_desc_assoc]
  rw [← G.mapShortComplex.map_comp, cokernel.π_desc]

/-- The composite connecting comparison is the ordered two-stage kernel/boundary/cokernel chain.

\(GF(\delta)=G(\kappa_{F,3})\star\kappa^F_{G,3}\star\delta_{GF}
\star\zeta^F_{G,1}\star G(\zeta_{F,1})\).

Source: derived here. -/
theorem map_δ_coefficientImage_comp (s : S.L₁.Splitting) (t : S.L₂.Splitting) :
    (F ⋙ G).map S.δ = G.map (S.coefficientKernelComparison F).τ₃ ≫
      ((S.coefficientImage F s t).coefficientKernelComparison G).τ₃ ≫
      (S.coefficientImage (F ⋙ G) s t).δ ≫
      ((S.coefficientImage F s t).coefficientCokernelComparison G).τ₁ ≫
      G.map (S.coefficientCokernelComparison F).τ₁ := by
  rw [S.map_δ_coefficientImage (F ⋙ G) s t,
    coefficientKernelComparison_comp S F G s t,
    coefficientCokernelComparison_comp S F G s t,
    ShortComplex.comp_τ₃, ShortComplex.comp_τ₁]
  simp only [Category.assoc]

end CategoryTheory.ShortComplex.SnakeInput
