/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Original target annihilators on scalar coefficient tensor images

Let R be a commutative ring, N an arbitrary R-module, and f₀:C₀→C₁ a
coefficient map. If s*r annihilates N, then s annihilates the actual image
of (r•f₀)⊗id_N and every specified quotient of that image. The worlds of
R, N, C₀ and C₁ are independent. There is no exactness or flatness input.

These equations retain the original image and quotient representatives.
They earn target annihilators for scalar boundary readouts, rather than
assuming that a quotient reader reflects zero or has an expected range.

Common notation: \((f_0)_N=f_0.\operatorname{lTensor}N\); \(Q\) is the specified image submodule.

Source: native tensor induction, LinearMap.lTensor_smul and quotient surjectivity.
-/

public section

set_option autoImplicit false

open scoped TensorProduct
namespace MathlibExt.TensorImageScalarCoefficientAnnihilators

universe uR uN u0 u1

variable {R : Type uR} [CommRing R]
variable {N : Type uN} [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} {C₁ : Type u1}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]

/-- If an actual scalar a annihilates N, it annihilates each original
tensor x∈N⊗C₁. The coefficient world is arbitrary and no tensor functor
is assumed exact or faithful.

\(aN=0\Longrightarrow a(N\otimes_R C_1)=0\).

Source: native tensor induction and the scalar value on pure tensors. -/
theorem target_scalar_annihilator_tensor (a : R) (ha : ∀ n : N, a • n = 0)
    (x : N ⊗[R] C₁) : a • x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => exact smul_zero a
  | tmul n c => rw [TensorProduct.smul_tmul', ha, TensorProduct.zero_tmul]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

/-- For actual coefficient f₀ and scalars s,r, an annihilator s*r on N
implies s•z=0 for every original z∈range((r•f₀).lTensor N). This retains
the specified image and does not replace it by an abstract equivalent module.

\((sr)N=0\Longrightarrow s\,\operatorname{range}((rf_0)_N)=0\).

Source: native tensor scalar-map law and the earned target tensor annihilator. -/
theorem scalar_coefficient_image_annihilator (f₀ : C₀ →ₗ[R] C₁)
    (s r : R) (hN : ∀ n : N, (s * r) • n = 0)
    (z : ((r • f₀).lTensor N).range) : s • z = 0 := by
  apply Subtype.ext
  obtain ⟨x, hx⟩ := z.property
  change s • z.val = 0
  rw [← hx, LinearMap.lTensor_smul]
  change s • (r • f₀.lTensor N x) = 0
  rw [smul_smul]
  exact target_scalar_annihilator_tensor (s * r) hN (f₀.lTensor N x)

/-- The same actual annihilator descends to any specified submodule
quotient of the original scalar coefficient image. For Q≤range((r•f₀)_N),
every y∈range((r•f₀)_N)/Q satisfies s•y=0.

\((sr)N=0\Longrightarrow s\bigl(\operatorname{range}((rf_0)_N)/Q\bigr)=0\).

Source: original image annihilation and native quotient projection surjectivity. -/
theorem scalar_coefficient_image_quotient_annihilator (f₀ : C₀ →ₗ[R] C₁)
    (s r : R) (hN : ∀ n : N, (s * r) • n = 0)
    (Q : Submodule R ((r • f₀).lTensor N).range)
    (y : ((r • f₀).lTensor N).range ⧸ Q) : s • y = 0 := by
  obtain ⟨z, rfl⟩ := Q.mkQ_surjective y
  rw [← map_smul, scalar_coefficient_image_annihilator f₀ s r hN, map_zero]

end MathlibExt.TensorImageScalarCoefficientAnnihilators
