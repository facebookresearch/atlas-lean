/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorDiagonalIntersection

/-!
# Canonical symmetrization into the wedge kernel

The map `t↦t+flip(t)` takes values in the native kernel of wedge
multiplication. Its restriction to that kernel is multiplication by two.
Together with signed unshuffle, its two composites give a decomposition
of twice the identity on the tensor square. No basis is chosen.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM

namespace exteriorPower

open scoped TensorProduct

variable (R : Type uR) [CommRing R]
  (M : Type uM) [AddCommGroup M] [Module R M]

/-- Symmetrization is a linear map into the native wedge kernel.

\(\sigma_M(t)=t+\tau(t)\in\ker\mu_M\).

Source: derived here. -/
def twoTensorKernelSymmetrization :
    M ⊗[R] M →ₗ[R] LinearMap.ker (twoTensorWedge R M) where
  toFun t := ⟨t + TensorProduct.comm R M M t,
    (twoTensorDiagonalSpan_le_ker_wedge R M) (add_comm_mem_twoTensorDiagonalSpan R M t)⟩
  map_add' x y := by
    apply Subtype.ext
    change (x + y) + TensorProduct.comm R M M (x + y) =
      (x + TensorProduct.comm R M M x) + (y + TensorProduct.comm R M M y)
    rw [map_add]
    abel
  map_smul' r t := by
    apply Subtype.ext
    change r • t + TensorProduct.comm R M M (r • t) =
      r • (t + TensorProduct.comm R M M t)
    rw [map_smul, smul_add]

/-- The underlying tensor of symmetrization is identity plus flip.

\(i_M\sigma_M=1+\tau\).

Source: derived here. -/
theorem subtype_comp_kernelSymmetrization :
    (LinearMap.ker (twoTensorWedge R M)).subtype.comp
        (twoTensorKernelSymmetrization R M) =
      LinearMap.id + (TensorProduct.comm R M M).toLinearMap := by
  apply LinearMap.ext
  intro t
  rfl

/-- The symmetrizer has its explicit underlying tensor value.

\(i_M(\sigma_M(t))=t+\tau(t)\).

Source: derived here. -/
theorem kernelSymmetrization_coe (t : M ⊗[R] M) :
    (twoTensorKernelSymmetrization R M t : M ⊗[R] M) =
      t + TensorProduct.comm R M M t := rfl

/-- A pure tensor is symmetrized by adding its reversed tensor.

\(i_M\sigma_M(x\otimes y)=x\otimes y+y\otimes x\).

Source: derived here. -/
theorem kernelSymmetrization_tmul (x y : M) :
    (twoTensorKernelSymmetrization R M (x ⊗ₜ[R] y) : M ⊗[R] M) =
      x ⊗ₜ[R] y + y ⊗ₜ[R] x := by
  rw [kernelSymmetrization_coe, TensorProduct.comm_tmul]

/-- The symmetrizer restricts to twice the identity on the wedge kernel.

\(\sigma_M i_M=2,1_{\ker\mu_M}\).

Source: derived here. -/
theorem kernelSymmetrization_comp_subtype :
    (twoTensorKernelSymmetrization R M).comp (LinearMap.ker (twoTensorWedge R M)).subtype =
      (2 : R) • (LinearMap.id : LinearMap.ker (twoTensorWedge R M) →ₗ[R]
        LinearMap.ker (twoTensorWedge R M)) := by
  apply LinearMap.ext
  intro d
  apply Subtype.ext
  change (d : M ⊗[R] M) + TensorProduct.comm R M M d = (2 : R) • (d : M ⊗[R] M)
  have hd : (d : M ⊗[R] M) ∈ twoTensorDiagonalSpan R M := by
    rw [← ker_twoTensorWedge]
    exact d.property
  have h := (twoTensorDiagonalSpan_le_ker_sub_comm R M) hd
  change (d : M ⊗[R] M) - TensorProduct.comm R M M d = 0 at h
  rw [(sub_eq_zero.mp h).symm, two_smul]

/-- Symmetrization on an actual kernel element doubles it.

\(\sigma_M(i_M d)=2d\).

Source: derived here. -/
theorem kernelSymmetrization_subtype (d : LinearMap.ker (twoTensorWedge R M)) :
    twoTensorKernelSymmetrization R M (d : M ⊗[R] M) = (2 : R) • d :=
  LinearMap.congr_fun (kernelSymmetrization_comp_subtype R M) d

/-- Symmetrization and signed unshuffle decompose twice the tensor identity.

\(i_M\sigma_M+\delta_M\mu_M=2,1_{M\otimes M}\).

Source: derived here. -/
theorem subtype_symmetrization_add_unshuffle_wedge :
    (LinearMap.ker (twoTensorWedge R M)).subtype.comp (twoTensorKernelSymmetrization R M) +
        (twoTensorUnshuffle R M).comp (twoTensorWedge R M) =
      (2 : R) • (LinearMap.id : M ⊗[R] M →ₗ[R] M ⊗[R] M) := by
  rw [subtype_comp_kernelSymmetrization, twoTensorUnshuffle_comp_wedge]
  apply LinearMap.ext
  intro t
  change (t + TensorProduct.comm R M M t) +
      (t - TensorProduct.comm R M M t) = (2 : R) • t
  rw [two_smul]
  abel

/-- Symmetrization annihilates every signed exterior tensor.

\(\sigma_M\delta_M=0\).

Source: derived here. -/
theorem kernelSymmetrization_comp_unshuffle :
    (twoTensorKernelSymmetrization R M).comp (twoTensorUnshuffle R M) = 0 := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  change twoTensorUnshuffle R M a +
      TensorProduct.comm R M M (twoTensorUnshuffle R M a) = 0
  have h := LinearMap.congr_fun (comm_comp_twoTensorUnshuffle R M) a
  change TensorProduct.comm R M M (twoTensorUnshuffle R M a) =
    -twoTensorUnshuffle R M a at h
  rw [h, add_neg_cancel]

end exteriorPower
