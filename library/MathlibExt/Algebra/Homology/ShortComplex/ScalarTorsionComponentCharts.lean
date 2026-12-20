/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarTorsionSnakeInput
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Actual component charts of scalar torsion rows

The three projection functors from short complexes preserve kernels and cokernels.
Their native comparison isomorphisms identify each component of the scalar kernel
row with the kernel of n·1 on that original component, and each quotient component
with its cokernel. The charts are constructed from those preservation instances;
no isomorphism is supplied as an extra input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex.ScalarTorsion

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] (R : ShortComplex C) (n : ℤ)

/-- The first torsion component is the kernel of n·1 on R.X₁. -/
def torsionX₁Iso : (torsionRow R n).X₁ ≅ kernel (n • 𝟙 R.X₁) :=
  PreservesKernel.iso (ShortComplex.π₁ : ShortComplex C ⥤ C) (scalarHom R n)

/-- The middle torsion component is the kernel of n·1 on R.X₂. -/
def torsionX₂Iso : (torsionRow R n).X₂ ≅ kernel (n • 𝟙 R.X₂) :=
  PreservesKernel.iso (ShortComplex.π₂ : ShortComplex C ⥤ C) (scalarHom R n)

/-- The final torsion component is the kernel of n·1 on R.X₃. -/
def torsionX₃Iso : (torsionRow R n).X₃ ≅ kernel (n • 𝟙 R.X₃) :=
  PreservesKernel.iso (ShortComplex.π₃ : ShortComplex C ⥤ C) (scalarHom R n)

/-- The first quotient component is the cokernel of n·1 on R.X₁. -/
def quotientX₁Iso : (quotientRow R n).X₁ ≅ cokernel (n • 𝟙 R.X₁) :=
  PreservesCokernel.iso (ShortComplex.π₁ : ShortComplex C ⥤ C) (scalarHom R n)

/-- The middle quotient component is the cokernel of n·1 on R.X₂. -/
def quotientX₂Iso : (quotientRow R n).X₂ ≅ cokernel (n • 𝟙 R.X₂) :=
  PreservesCokernel.iso (ShortComplex.π₂ : ShortComplex C ⥤ C) (scalarHom R n)

/-- The final quotient component is the cokernel of n·1 on R.X₃. -/
def quotientX₃Iso : (quotientRow R n).X₃ ≅ cokernel (n • 𝟙 R.X₃) :=
  PreservesCokernel.iso (ShortComplex.π₃ : ShortComplex C ⥤ C) (scalarHom R n)

/-- The inverse first torsion chart preserves its kernel inclusion. -/
@[reassoc]
theorem torsionX₁Iso_inv_ι :
    (torsionX₁Iso R n).inv ≫ (kernel.ι (scalarHom R n)).τ₁ = kernel.ι (n • 𝟙 R.X₁) :=
  PreservesKernel.iso_inv_ι _ _

/-- The inverse middle torsion chart preserves its kernel inclusion. -/
@[reassoc]
theorem torsionX₂Iso_inv_ι :
    (torsionX₂Iso R n).inv ≫ (kernel.ι (scalarHom R n)).τ₂ = kernel.ι (n • 𝟙 R.X₂) :=
  PreservesKernel.iso_inv_ι _ _

/-- The inverse final torsion chart preserves its kernel inclusion. -/
@[reassoc]
theorem torsionX₃Iso_inv_ι :
    (torsionX₃Iso R n).inv ≫ (kernel.ι (scalarHom R n)).τ₃ = kernel.ι (n • 𝟙 R.X₃) :=
  PreservesKernel.iso_inv_ι _ _

/-- The forward first quotient chart preserves its cokernel projection. -/
@[reassoc]
theorem quotientX₁Iso_π :
    (cokernel.π (scalarHom R n)).τ₁ ≫ (quotientX₁Iso R n).hom =
      cokernel.π (n • 𝟙 R.X₁) := by
  exact PreservesCokernel.π_iso_hom _ _

/-- The forward middle quotient chart preserves its cokernel projection. -/
@[reassoc]
theorem quotientX₂Iso_π :
    (cokernel.π (scalarHom R n)).τ₂ ≫ (quotientX₂Iso R n).hom =
      cokernel.π (n • 𝟙 R.X₂) := by
  exact PreservesCokernel.π_iso_hom _ _

/-- The forward final quotient chart preserves its cokernel projection. -/
@[reassoc]
theorem quotientX₃Iso_π :
    (cokernel.π (scalarHom R n)).τ₃ ≫ (quotientX₃Iso R n).hom =
      cokernel.π (n • 𝟙 R.X₃) := by
  exact PreservesCokernel.π_iso_hom _ _

end CategoryTheory.ShortComplex.ScalarTorsion
