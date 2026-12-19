/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageSemilinearIdentityAndHeight
public import MathlibExt.Algebra.Module.TensorImageSemilinearConnectingKernels
public import MathlibExt.Algebra.Module.TensorImageSemilinearScalarReadouts

/-!
# Actual identities on original semilinear connecting kernels and cokernels

Keep an original source i:M→N and exact coefficient pair f,g with g
surjective over an arbitrary commutative ring R. Identity ring, source
and coefficient maps give identity on the original connecting kernel
and its specified further cokernel. All carrier worlds and the original
connecting height remain unchanged.

The laws use the actual native semilinear restrictions and quotient
values. No connecting comparison isomorphism, chosen source replacement
or faithful tensor reader is an input.

Source: actual raw image/kernel/quotient identity laws and original
connecting-kernel and connecting-cokernel values.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorImageSemilinearConnectingIdentity

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorImageSemilinearOriginalSquares
open MathlibExt.TensorImageSemilinearOriginalQuotients
open MathlibExt.TensorImageSemilinearIdentityAndHeight
open MathlibExt.TensorImageSemilinearConnectingKernels
open MathlibExt.TensorImageSemilinearScalarReadouts

universe uR uM uN u0 u1 u2 uH

variable {R : Type uR} [CommRing R]
variable {M : Type uM} {N : Type uN}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} {C₁ : Type u1} {C₂ : Type u2}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup C₂] [Module R C₂]

/-- Actual identity coefficients and the identity ring map give identity
on ker(D_R), with the same original source and connecting height.
The underlying raw tensor-kernel identity was already earned.

Source: actual connecting-kernel values and original raw identity. -/
theorem tensorImageSemilinearConnectingKernelMap_id
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N) :
    tensorImageSemilinearConnectingKernelMap.{uR, uR, uM, uN, uM, uN,
      u0, u1, u2, uH, u0, u1, u2, uH} (RingHom.id R) f g hfg hg f g hfg hg
        i i LinearMap.id LinearMap.id LinearMap.id LinearMap.id LinearMap.id
          (by simp) (by simp) (by simp) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [tensorImageSemilinearConnectingKernelMap_value,
    tensorImageSemilinearKernelMap_id, LinearMap.id_apply]

/-- Actual identity coefficients and the identity ring map give identity
on the specified original further quotient T_R/range(D_R). Both quotient
projections and the original connecting height remain fixed.

Source: actual further quotient values and original raw quotient identity. -/
theorem tensorImageSemilinearConnectingCokernelMap_id
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N) :
    tensorImageSemilinearConnectingCokernelMap.{uR, uR, uM, uN, uM, uN,
      u0, u1, u2, uH, u0, u1, u2, uH} (RingHom.id R) f g hfg hg f g hfg hg
        i i LinearMap.id LinearMap.id LinearMap.id LinearMap.id LinearMap.id
          (by simp) (by simp) (by simp) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  obtain ⟨y, rfl⟩ := (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i).range.mkQ_surjective z
  simp only [tensorImageSemilinearConnectingCokernelMap_mkQ,
    tensorImageSemilinearCokernelMap_id, LinearMap.id_apply]

end MathlibExt.TensorImageSemilinearConnectingIdentity
