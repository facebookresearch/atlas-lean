/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
# The coefficient image of a snake diagram with split rows

An additive functor sends the two split rows of a snake diagram to split
rows. Recompute the kernel and cokernel of the coefficient-image middle
map to obtain a snake input in the coefficient category. The original
kernel inclusion and cokernel projection induce raw comparison maps to
and from these new rows.

The construction does not require the functor to preserve kernels,
cokernels or arbitrary exact sequences.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.SnakeInput

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (S : SnakeInput C) (F : C ⥤ D) [F.Additive]

/-- Split source rows give a coefficient-image snake input with recomputed kernel and cokernel.

\(\ker F(v_{12})\to F(L_1)\to F(L_2)\to\operatorname{coker}F(v_{12})\).

Source: derived here. -/
def coefficientImage (s : S.L₁.Splitting) (t : S.L₂.Splitting) : SnakeInput D where
  L₀ := kernel (F.mapShortComplex.map S.v₁₂)
  L₁ := S.L₁.map F
  L₂ := S.L₂.map F
  L₃ := cokernel (F.mapShortComplex.map S.v₁₂)
  v₀₁ := kernel.ι (F.mapShortComplex.map S.v₁₂)
  v₁₂ := F.mapShortComplex.map S.v₁₂
  v₂₃ := cokernel.π (F.mapShortComplex.map S.v₁₂)
  w₀₂ := kernel.condition _
  w₁₃ := cokernel.condition _
  h₀ := kernelIsKernel _
  h₃ := cokernelIsCokernel _
  L₁_exact := (s.map F).exact
  epi_L₁_g := (s.map F).epi_g
  L₂_exact := (t.map F).exact
  mono_L₂_f := (t.map F).mono_f

/-- The coefficient image of the original kernel row maps to the recomputed kernel row.

\(\kappa:F(L_0)\to\ker F(v_{12})\).

Source: derived here. -/
def coefficientKernelComparison : S.L₀.map F ⟶ kernel (F.mapShortComplex.map S.v₁₂) :=
  kernel.lift (F.mapShortComplex.map S.v₁₂) (F.mapShortComplex.map S.v₀₁) (by
    rw [← F.mapShortComplex.map_comp, S.w₀₂]
    apply ShortComplex.hom_ext
    · exact F.map_zero
    · exact F.map_zero
    · exact F.map_zero)

/-- The recomputed cokernel row maps to the coefficient image of the original cokernel row.

\(\zeta:\operatorname{coker}F(v_{12})\to F(L_3)\).

Source: derived here. -/
def coefficientCokernelComparison : cokernel (F.mapShortComplex.map S.v₁₂) ⟶ S.L₃.map F :=
  cokernel.desc (F.mapShortComplex.map S.v₁₂) (F.mapShortComplex.map S.v₂₃) (by
    rw [← F.mapShortComplex.map_comp, S.w₁₃]
    apply ShortComplex.hom_ext
    · exact F.map_zero
    · exact F.map_zero
    · exact F.map_zero)

/-- The kernel comparison recovers the mapped third-column kernel inclusion.

\(\kappa_3\star(v^F_{01})_3=F(v_{01,3})\).

Source: derived here. -/
theorem coefficientKernelComparison_head :
    (coefficientKernelComparison S F).τ₃ ≫
      (kernel.ι (F.mapShortComplex.map S.v₁₂)).τ₃ =
      F.map S.v₀₁.τ₃ := by
  have h : coefficientKernelComparison S F ≫ kernel.ι (F.mapShortComplex.map S.v₁₂) =
      F.mapShortComplex.map S.v₀₁ := kernel.lift_ι _ _ _
  exact congrArg ShortComplex.Hom.τ₃ h

/-- The cokernel comparison recovers the mapped first-column cokernel projection.

\((v^F_{23})_1\star\zeta_1=F(v_{23,1})\).

Source: derived here. -/
theorem coefficientCokernelComparison_tail :
    (cokernel.π (F.mapShortComplex.map S.v₁₂)).τ₁ ≫
      (coefficientCokernelComparison S F).τ₁ =
      F.map S.v₂₃.τ₁ := by
  have h : cokernel.π (F.mapShortComplex.map S.v₁₂) ≫ coefficientCokernelComparison S F =
      F.mapShortComplex.map S.v₂₃ := cokernel.π_desc _ _ _
  exact congrArg ShortComplex.Hom.τ₁ h

end CategoryTheory.ShortComplex.SnakeInput

