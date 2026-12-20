/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyComparisonDefectCoefficient

/-!
# Additive coefficient action on homology-comparison defects

Adding original coefficient transformations adds their induced defect maps.
The kernel statement is detected by inclusion and the cokernel statement by
projection. The resulting additive homomorphisms retain integral scalar actions
without requiring an invertible comparison or an exact coefficient functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.HomologyComparisonDefect

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F G : C ⥤ D) [F.Additive] [G.Additive] (S : ShortComplex C)
  [PreservesColimit (parallelPair S.toCycles 0) F]
  [PreservesColimit (parallelPair S.toCycles 0) G]

/-- Kernel transport adds the original coefficient components. -/
lemma coefficientKernel_add (τ σ : F ⟶ G) :
    coefficientKernel F G S (τ + σ) =
      coefficientKernel F G S τ + coefficientKernel F G S σ := by
  apply (cancel_mono (kernel.ι (homologyCokernelComparison S G))).1
  rw [Preadditive.add_comp, coefficientKernel_ι, coefficientKernel_ι,
    coefficientKernel_ι]
  change kernel.ι (homologyCokernelComparison S F) ≫ (τ.app S.homology + σ.app S.homology) =
    kernel.ι (homologyCokernelComparison S F) ≫ τ.app S.homology +
      kernel.ι (homologyCokernelComparison S F) ≫ σ.app S.homology
  exact Preadditive.comp_add _ _ _

/-- Cokernel transport adds homology of the original coefficient transformations. -/
lemma coefficientCokernel_add (τ σ : F ⟶ G) :
    coefficientCokernel F G S (τ + σ) =
      coefficientCokernel F G S τ + coefficientCokernel F G S σ := by
  have hs : S.mapNatTrans (τ + σ) = S.mapNatTrans τ + S.mapNatTrans σ := by
    apply ShortComplex.hom_ext <;> rfl
  apply (cancel_epi (cokernel.π (homologyCokernelComparison S F))).1
  rw [Preadditive.comp_add, π_coefficientCokernel, π_coefficientCokernel,
    π_coefficientCokernel, hs, homologyMap_add, Preadditive.add_comp]

/-- Original coefficient transformations act additively on the kernel defect. -/
def coefficientKernelAddHom : (F ⟶ G) →+ (kernelObj F S ⟶ kernelObj G S) where
  toFun := coefficientKernel F G S
  map_zero' := coefficientKernel_zero F G S
  map_add' := coefficientKernel_add F G S

/-- Original coefficient transformations act additively on the cokernel defect. -/
def coefficientCokernelAddHom : (F ⟶ G) →+ (cokernelObj F S ⟶ cokernelObj G S) where
  toFun := coefficientCokernel F G S
  map_zero' := coefficientCokernel_zero F G S
  map_add' := coefficientCokernel_add F G S

/-- The additive kernel action is the native induced map of the coefficient square. -/
@[simp]
lemma coefficientKernelAddHom_apply (τ : F ⟶ G) :
    coefficientKernelAddHom F G S τ = coefficientKernel F G S τ := rfl

/-- The additive cokernel action is the native induced map of that same square. -/
@[simp]
lemma coefficientCokernelAddHom_apply (τ : F ⟶ G) :
    coefficientCokernelAddHom F G S τ = coefficientCokernel F G S τ := rfl

end CategoryTheory.ShortComplex.HomologyComparisonDefect
