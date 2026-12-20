/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Original integer kernels and native torsion supports

The native module-category kernel chart identifies the actual integer scalar
kernel with its native linear kernel. Restriction to integer scalars identifies
that kernel with the existing native torsion submodule. The original coefficient
map retains the same underlying value, even when the original coefficient ring
is not commutative. No new torsion-submodule or kernel-comparison factory is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

universe u v

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]

/-- The original scalar linear kernel restricts to the existing native integer torsion support. -/
theorem integerKernel_restrict_eq_torsionBy (n : ℤ) :
    (((n • 𝟙 (ModuleCat.of R M)).hom.ker).restrictScalars ℤ) =
      Submodule.torsionBy ℤ M n := by
  ext x
  rw [Submodule.mem_torsionBy_iff]
  change ((n • 𝟙 (ModuleCat.of R M)).hom x = 0) ↔ n • x = 0
  rfl

/-- The actual original scalar kernel has the existing native integer torsion support chart. -/
def integerKernelNativeTorsionEquiv (n : ℤ) :
    kernel (n • 𝟙 (ModuleCat.of R M)) ≃ₗ[ℤ] Submodule.torsionBy ℤ M n :=
  (((kernelIsoKer (n • 𝟙 (ModuleCat.of R M))).toLinearEquiv.restrictScalars ℤ).trans
    ((Submodule.restrictScalarsEquiv ℤ
      (n • 𝟙 (ModuleCat.of R M)).hom.ker).symm.restrictScalars ℤ)).trans
      (LinearEquiv.ofEq _ _ (integerKernel_restrict_eq_torsionBy R M n))

/-- The native torsion chart retains the actual original kernel inclusion value. -/
theorem integerKernelNativeTorsionEquiv_apply (n : ℤ)
    (x : kernel (n • 𝟙 (ModuleCat.of R M))) :
    (integerKernelNativeTorsionEquiv R M n x : M) =
      (kernel.ι (n • 𝟙 (ModuleCat.of R M))).hom x := by
  change (((kernelIsoKer (n • 𝟙 (ModuleCat.of R M))).hom.hom x :
    (n • 𝟙 (ModuleCat.of R M)).hom.ker) : M) = _
  have H := congrArg (fun f => f.hom x)
    (kernelIsoKer_hom_ker_subtype (n • 𝟙 (ModuleCat.of R M)))
  simpa [ModuleCat.hom_comp] using H

/-- The inverse native torsion chart retains its original representative. -/
theorem integerKernelNativeTorsionEquiv_symm_ι (n : ℤ) (x : Submodule.torsionBy ℤ M n) :
    (kernel.ι (n • 𝟙 (ModuleCat.of R M))).hom
      ((integerKernelNativeTorsionEquiv R M n).symm x) = (x : M) := by
  have H := integerKernelNativeTorsionEquiv_apply R M n
    ((integerKernelNativeTorsionEquiv R M n).symm x)
  rw [LinearEquiv.apply_symm_apply] at H
  exact H.symm

end ModuleCat
