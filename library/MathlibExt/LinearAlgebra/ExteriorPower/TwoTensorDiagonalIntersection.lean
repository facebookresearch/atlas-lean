/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorDiagonalKernel
public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorFreeImage

/-!
# Signed-image intersection and doubling

The intersection of the signed exterior image with the diagonal span is
the image of the two-torsion submodule of the exterior square. This is a
consequence of the reverse composite `μδ=2`. For a free module, diagonal
tensors are also exactly the tensors fixed by ordinary flip. Injective
doubling makes the signed-image intersection zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM

namespace exteriorPower

open scoped TensorProduct

variable (R : Type uR) [CommRing R]
  (M : Type uM) [AddCommGroup M] [Module R M]

/-- Tensor flip negates wedge multiplication.

\(\mu_M\tau=-\mu_M\).

Source: derived here. -/
theorem twoTensorWedge_comp_comm :
    (twoTensorWedge R M).comp (TensorProduct.comm R M M).toLinearMap =
      -twoTensorWedge R M := by
  apply LinearMap.ext
  intro t
  change twoTensorWedge R M (TensorProduct.comm R M M t) = -twoTensorWedge R M t
  refine TensorProduct.inductionOn t ?_ ?_
  · intro x y
    rw [TensorProduct.comm_tmul]
    exact twoTensorWedge_swap R M x y
  · intro x y hx hy
    simp only [map_add, hx, hy, neg_add]

/-- Every diagonal-span tensor is fixed by ordinary tensor flip.

\(D_M\subseteq\ker(1-\tau)\).

Source: derived here. -/
theorem twoTensorDiagonalSpan_le_ker_sub_comm :
    twoTensorDiagonalSpan R M ≤
      LinearMap.ker (LinearMap.id - (TensorProduct.comm R M M).toLinearMap) := by
  apply Submodule.span_le.mpr
  rintro t ⟨x, rfl⟩
  change x ⊗ₜ[R] x - TensorProduct.comm R M M (x ⊗ₜ[R] x) = 0
  rw [TensorProduct.comm_tmul, sub_self]

/-- The symmetrized part of every tensor belongs to the diagonal span.

\(t+\tau(t)\in D_M\).

Source: derived here. -/
theorem add_comm_mem_twoTensorDiagonalSpan (t : M ⊗[R] M) :
    t + TensorProduct.comm R M M t ∈ twoTensorDiagonalSpan R M := by
  apply (twoTensorWedge_eq_zero_iff_diagonal R M _).mp
  rw [map_add]
  have h := LinearMap.congr_fun (twoTensorWedge_comp_comm R M) t
  change twoTensorWedge R M (TensorProduct.comm R M M t) = -twoTensorWedge R M t at h
  rw [h, add_neg_cancel]

/-- The diagonal span consists exactly of flip-fixed tensors when the module is free.

\(D_M=\ker(1-\tau)\quad(M\text{ free})\).

Source: derived here. -/
theorem twoTensorDiagonalSpan_eq_ker_sub_comm_of_free [Module.Free R M] :
    twoTensorDiagonalSpan R M =
      LinearMap.ker (LinearMap.id - (TensorProduct.comm R M M).toLinearMap) := by
  apply le_antisymm (twoTensorDiagonalSpan_le_ker_sub_comm R M)
  intro t ht
  apply (twoTensorWedge_eq_zero_iff_diagonal R M t).mp
  apply twoTensorUnshuffle_injective_of_free R M
  have h := LinearMap.congr_fun (twoTensorUnshuffle_comp_wedge R M) t
  change (LinearMap.id - (TensorProduct.comm R M M).toLinearMap) t = 0 at ht
  change twoTensorUnshuffle R M (twoTensorWedge R M t) =
    (LinearMap.id - (TensorProduct.comm R M M).toLinearMap) t at h
  rw [h, ht, map_zero]

/-- Signed tensors in the diagonal span are exactly the images of exterior two-torsion.

\(\operatorname{im}\delta_M\cap D_M=\delta_M(\ker(2\,1))\).

Source: derived here. -/
theorem range_unshuffle_inf_diagonal :
    LinearMap.range (twoTensorUnshuffle R M) ⊓ twoTensorDiagonalSpan R M =
      (LinearMap.ker ((2 : R) • (LinearMap.id : ⋀[R]^2 M →ₗ[R] ⋀[R]^2 M))).map
        (twoTensorUnshuffle R M) := by
  ext t
  constructor
  · rintro ⟨⟨a, rfl⟩, ha⟩
    refine ⟨a, ?_, rfl⟩
    change (2 : R) • a = 0
    have h := (twoTensorWedge_eq_zero_iff_diagonal R M _).mpr ha
    have hc := LinearMap.congr_fun (twoTensorWedge_comp_unshuffle R M) a
    change twoTensorWedge R M (twoTensorUnshuffle R M a) = (2 : R) • a at hc
    rwa [hc] at h
  · rintro ⟨a, ha, rfl⟩
    change (2 : R) • a = 0 at ha
    refine ⟨⟨a, rfl⟩, (twoTensorWedge_eq_zero_iff_diagonal R M _).mp ?_⟩
    have h := LinearMap.congr_fun (twoTensorWedge_comp_unshuffle R M) a
    change twoTensorWedge R M (twoTensorUnshuffle R M a) = (2 : R) • a at h
    rwa [ha] at h

/-- A signed exterior tensor belongs to the diagonal span exactly when its exterior
input is two-torsion.

\(\delta_M(a)\in D_M\iff2a=0\).

Source: derived here. -/
theorem unshuffle_mem_diagonal_iff_two_smul (a : ⋀[R]^2 M) :
    twoTensorUnshuffle R M a ∈ twoTensorDiagonalSpan R M ↔ (2 : R) • a = 0 := by
  rw [← twoTensorWedge_eq_zero_iff_diagonal]
  have h := LinearMap.congr_fun (twoTensorWedge_comp_unshuffle R M) a
  change twoTensorWedge R M (twoTensorUnshuffle R M a) = (2 : R) • a at h
  rw [h]

/-- The signed image lies in the diagonal span exactly when doubling the exterior
square is zero.

\(\operatorname{im}\delta_M\subseteq D_M\iff2,1_{\wedge^2M}=0\).

Source: derived here. -/
theorem range_unshuffle_le_diagonal_iff_two_id_zero :
    LinearMap.range (twoTensorUnshuffle R M) ≤ twoTensorDiagonalSpan R M ↔
      (2 : R) • (LinearMap.id : ⋀[R]^2 M →ₗ[R] ⋀[R]^2 M) = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro a
    exact (unshuffle_mem_diagonal_iff_two_smul R M a).mp (h ⟨a, rfl⟩)
  · intro h t ht
    obtain ⟨a, rfl⟩ := ht
    apply (unshuffle_mem_diagonal_iff_two_smul R M a).mpr
    exact LinearMap.congr_fun h a

/-- Injective doubling makes the signed-image intersection with the diagonal span zero.

\(2:\wedge^2M\hookrightarrow\wedge^2M\Longrightarrow\operatorname{im}\delta_M\cap D_M=0\).

Source: derived here. -/
theorem range_unshuffle_inf_diagonal_eq_bot_of_two_injective
    (h2 : Function.Injective fun a : ⋀[R]^2 M => (2 : R) • a) :
    LinearMap.range (twoTensorUnshuffle R M) ⊓ twoTensorDiagonalSpan R M = ⊥ := by
  apply le_antisymm _ bot_le
  rintro t ⟨⟨a, rfl⟩, ha⟩
  have h := (unshuffle_mem_diagonal_iff_two_smul R M a).mp ha
  have hz : a = 0 := h2 (by simpa only [smul_zero] using h)
  change twoTensorUnshuffle R M a = 0
  rw [hz, map_zero]

end exteriorPower
