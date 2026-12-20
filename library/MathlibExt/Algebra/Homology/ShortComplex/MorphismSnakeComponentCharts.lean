/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.MorphismSnakeNaturality
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Native component charts for ordinary row-morphism defects

The three projection functors from short complexes preserve kernels and
cokernels. Their native comparison isomorphisms identify the six terms of the
Snake defect sequence with kernels and cokernels of the actual component maps.
The connecting map in these charts has an explicit compatible-lift law.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S T : ShortComplex C} (φ : S ⟶ T)

/-- The first kernel-row term is the native kernel of the first component. -/
def morphismSnakeKernelIso₁ : (kernel φ).X₁ ≅ kernel φ.τ₁ :=
  PreservesKernel.iso (π₁ : ShortComplex C ⥤ C) φ

/-- The second kernel-row term is the native kernel of the second component. -/
def morphismSnakeKernelIso₂ : (kernel φ).X₂ ≅ kernel φ.τ₂ :=
  PreservesKernel.iso (π₂ : ShortComplex C ⥤ C) φ

/-- The third kernel-row term is the native kernel of the third component. -/
def morphismSnakeKernelIso₃ : (kernel φ).X₃ ≅ kernel φ.τ₃ :=
  PreservesKernel.iso (π₃ : ShortComplex C ⥤ C) φ

/-- The first cokernel-row term is the native cokernel of the first component. -/
def morphismSnakeCokernelIso₁ : (cokernel φ).X₁ ≅ cokernel φ.τ₁ :=
  PreservesCokernel.iso (π₁ : ShortComplex C ⥤ C) φ

/-- The second cokernel-row term is the native cokernel of the second component. -/
def morphismSnakeCokernelIso₂ : (cokernel φ).X₂ ≅ cokernel φ.τ₂ :=
  PreservesCokernel.iso (π₂ : ShortComplex C ⥤ C) φ

/-- The third cokernel-row term is the native cokernel of the third component. -/
def morphismSnakeCokernelIso₃ : (cokernel φ).X₃ ≅ cokernel φ.τ₃ :=
  PreservesCokernel.iso (π₃ : ShortComplex C ⥤ C) φ

/-- The first inverse kernel chart preserves the actual kernel inclusion. -/
@[reassoc] theorem morphismSnakeKernelIso₁_inv_ι :
    (morphismSnakeKernelIso₁ φ).inv ≫ (kernel.ι φ).τ₁ = kernel.ι φ.τ₁ :=
  PreservesKernel.iso_inv_ι (π₁ : ShortComplex C ⥤ C) φ

/-- The second inverse kernel chart preserves the actual kernel inclusion. -/
@[reassoc] theorem morphismSnakeKernelIso₂_inv_ι :
    (morphismSnakeKernelIso₂ φ).inv ≫ (kernel.ι φ).τ₂ = kernel.ι φ.τ₂ :=
  PreservesKernel.iso_inv_ι (π₂ : ShortComplex C ⥤ C) φ

/-- The third inverse kernel chart preserves the actual kernel inclusion. -/
@[reassoc] theorem morphismSnakeKernelIso₃_inv_ι :
    (morphismSnakeKernelIso₃ φ).inv ≫ (kernel.ι φ).τ₃ = kernel.ι φ.τ₃ :=
  PreservesKernel.iso_inv_ι (π₃ : ShortComplex C ⥤ C) φ

/-- The first cokernel chart preserves the actual cokernel projection. -/
@[reassoc] theorem morphismSnakeCokernelIso₁_π :
    (cokernel.π φ).τ₁ ≫ (morphismSnakeCokernelIso₁ φ).hom = cokernel.π φ.τ₁ :=
  PreservesCokernel.π_iso_hom (π₁ : ShortComplex C ⥤ C) φ

/-- The second cokernel chart preserves the actual cokernel projection. -/
@[reassoc] theorem morphismSnakeCokernelIso₂_π :
    (cokernel.π φ).τ₂ ≫ (morphismSnakeCokernelIso₂ φ).hom = cokernel.π φ.τ₂ :=
  PreservesCokernel.π_iso_hom (π₂ : ShortComplex C ⥤ C) φ

/-- The third cokernel chart preserves the actual cokernel projection. -/
@[reassoc] theorem morphismSnakeCokernelIso₃_π :
    (cokernel.π φ).τ₃ ≫ (morphismSnakeCokernelIso₃ φ).hom = cokernel.π φ.τ₃ :=
  PreservesCokernel.π_iso_hom (π₃ : ShortComplex C ⥤ C) φ

variable (hS : S.Exact) (hT : T.Exact) [Epi S.g] [Mono T.f]

/-- The native connecting map in the actual component-kernel and component-cokernel charts. -/
def morphismSnakeCanonicalδ : kernel φ.τ₃ ⟶ cokernel φ.τ₁ :=
  (morphismSnakeKernelIso₃ φ).inv ≫ morphismSnakeδ φ hS hT ≫
    (morphismSnakeCokernelIso₁ φ).hom

/-- Compatible lifts in the ordinary rows compute the canonical connecting map.
The source representative lies in the actual third-component kernel and its two
chosen lifts satisfy the original row equations. -/
@[reassoc] theorem morphismSnakeCanonicalδ_eq {A : C}
    (x₃ : A ⟶ kernel φ.τ₃) (x₂ : A ⟶ S.X₂) (x₁ : A ⟶ T.X₁)
    (h₂ : x₂ ≫ S.g = x₃ ≫ kernel.ι φ.τ₃)
    (h₁ : x₁ ≫ T.f = x₂ ≫ φ.τ₂) :
    x₃ ≫ morphismSnakeCanonicalδ φ hS hT = x₁ ≫ cokernel.π φ.τ₁ := by
  have h₂' : x₂ ≫ S.g =
      (x₃ ≫ (morphismSnakeKernelIso₃ φ).inv) ≫ (kernel.ι φ).τ₃ := by
    simpa only [Category.assoc, morphismSnakeKernelIso₃_inv_ι] using h₂
  calc
    x₃ ≫ morphismSnakeCanonicalδ φ hS hT =
        ((x₃ ≫ (morphismSnakeKernelIso₃ φ).inv) ≫ morphismSnakeδ φ hS hT) ≫
          (morphismSnakeCokernelIso₁ φ).hom := by
      simp only [morphismSnakeCanonicalδ, Category.assoc]
    _ = (x₁ ≫ (cokernel.π φ).τ₁) ≫ (morphismSnakeCokernelIso₁ φ).hom := by
      rw [morphismSnakeδ_eq φ hS hT _ x₂ x₁ h₂' h₁]
    _ = x₁ ≫ cokernel.π φ.τ₁ := by
      simp only [Category.assoc, morphismSnakeCokernelIso₁_π]

end CategoryTheory.ShortComplex
