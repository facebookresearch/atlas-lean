/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.MorphismSnakeCanonicalRows

/-!
# The exact sequence of actual component defects

The component-kernel row, the two rows adjacent to the connecting map, and the
component-cokernel row form the complete actual six-term defect sequence.
Their comparison charts preserve all original native arrows. Exactness is
transported from the native Snake sequence, and both adjacent exact rows are
available separately for lifting and descent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S T : ShortComplex C} (φ : S ⟶ T)
variable (hS : S.Exact) (hT : T.Exact) [Epi S.g] [Mono T.f]

private theorem morphismSnakeKernelSecond_canonicalδ :
    morphismSnakeKernelSecond φ ≫ morphismSnakeCanonicalδ φ hS hT = 0 := by
  have h₂ : kernel.ι φ.τ₂ ≫ S.g =
      morphismSnakeKernelSecond φ ≫ kernel.ι φ.τ₃ := by
    symm
    exact kernel.lift_ι _ _ _
  have h₁ : (0 : kernel φ.τ₂ ⟶ T.X₁) ≫ T.f = kernel.ι φ.τ₂ ≫ φ.τ₂ := by
    simp only [Limits.zero_comp, kernel.condition]
  simpa only [Limits.zero_comp] using
    (morphismSnakeCanonicalδ_eq φ hS hT (morphismSnakeKernelSecond φ)
      (kernel.ι φ.τ₂) (0 : kernel φ.τ₂ ⟶ T.X₁) h₂ h₁)

private theorem morphismSnakeCanonicalδ_cokernelFirst :
    morphismSnakeCanonicalδ φ hS hT ≫ morphismSnakeCokernelFirst φ = 0 := by
  simp only [morphismSnakeCanonicalδ, Category.assoc]
  rw [morphismSnakeCokernelIso_first]
  simp only [morphismSnakeδ_cokernel_f_assoc, Limits.comp_zero]

/-- The actual row from the second kernel component to the first cokernel component. -/
def morphismSnakeCanonicalLeftBoundaryRow : ShortComplex C :=
  ShortComplex.mk (morphismSnakeKernelSecond φ) (morphismSnakeCanonicalδ φ hS hT)
    (morphismSnakeKernelSecond_canonicalδ φ hS hT)

/-- The actual row from the third kernel component to the second cokernel component. -/
def morphismSnakeCanonicalRightBoundaryRow : ShortComplex C :=
  ShortComplex.mk (morphismSnakeCanonicalδ φ hS hT) (morphismSnakeCokernelFirst φ)
    (morphismSnakeCanonicalδ_cokernelFirst φ hS hT)

/-- The native first connecting row is identified with the actual component boundary row. -/
def morphismSnakeCanonicalLeftBoundaryRowIso :
    (morphismSnakeInput φ hS hT).L₁' ≅ morphismSnakeCanonicalLeftBoundaryRow φ hS hT :=
  ShortComplex.isoMk (morphismSnakeKernelIso₂ φ) (morphismSnakeKernelIso₃ φ)
    (morphismSnakeCokernelIso₁ φ)
    (morphismSnakeKernelIso_second φ)
    (by simp only [morphismSnakeCanonicalδ, Category.assoc, Iso.hom_inv_id_assoc])

/-- The native second connecting row is identified with the actual component boundary row. -/
def morphismSnakeCanonicalRightBoundaryRowIso :
    (morphismSnakeInput φ hS hT).L₂' ≅ morphismSnakeCanonicalRightBoundaryRow φ hS hT :=
  ShortComplex.isoMk (morphismSnakeKernelIso₃ φ) (morphismSnakeCokernelIso₁ φ)
    (morphismSnakeCokernelIso₂ φ)
    (by simp only [morphismSnakeCanonicalδ, Category.assoc, Iso.hom_inv_id_assoc])
    (morphismSnakeCokernelIso_first φ)

/-- The component boundary row is exact at the third kernel component. -/
theorem morphismSnakeCanonicalLeftBoundaryRow_exact :
    (morphismSnakeCanonicalLeftBoundaryRow φ hS hT).Exact :=
  exact_of_iso (morphismSnakeCanonicalLeftBoundaryRowIso φ hS hT)
    ((morphismSnakeInput φ hS hT).L₁'_exact)

/-- The component boundary row is exact at the first cokernel component. -/
theorem morphismSnakeCanonicalRightBoundaryRow_exact :
    (morphismSnakeCanonicalRightBoundaryRow φ hS hT).Exact :=
  exact_of_iso (morphismSnakeCanonicalRightBoundaryRowIso φ hS hT)
    ((morphismSnakeInput φ hS hT).L₂'_exact)

/-- The actual kernels and cokernels of the three component maps form the complete sequence. -/
def morphismSnakeCanonicalSequence : ComposableArrows C 5 :=
  .mk₅ (morphismSnakeKernelFirst φ) (morphismSnakeKernelSecond φ)
    (morphismSnakeCanonicalδ φ hS hT) (morphismSnakeCokernelFirst φ)
    (morphismSnakeCokernelSecond φ)

/-- All six native component charts preserve the complete five-arrow defect sequence. -/
def morphismSnakeCanonicalSequenceIso :
    morphismSnakeSequence φ hS hT ≅ morphismSnakeCanonicalSequence φ hS hT :=
  ComposableArrows.isoMk₅ (morphismSnakeKernelIso₁ φ) (morphismSnakeKernelIso₂ φ)
    (morphismSnakeKernelIso₃ φ) (morphismSnakeCokernelIso₁ φ)
    (morphismSnakeCokernelIso₂ φ) (morphismSnakeCokernelIso₃ φ)
    (morphismSnakeKernelIso_first φ) (morphismSnakeKernelIso_second φ)
    (by simp only [morphismSnakeCanonicalδ, Category.assoc, Iso.hom_inv_id_assoc])
    (morphismSnakeCokernelIso_first φ) (morphismSnakeCokernelIso_second φ)

/-- The complete component-defect sequence is exact at all four interior objects. -/
theorem morphismSnakeCanonicalSequence_exact :
    (morphismSnakeCanonicalSequence φ hS hT).Exact :=
  ComposableArrows.exact_of_iso (morphismSnakeCanonicalSequenceIso φ hS hT)
    (morphismSnakeSequence_exact φ hS hT)

end CategoryTheory.ShortComplex
