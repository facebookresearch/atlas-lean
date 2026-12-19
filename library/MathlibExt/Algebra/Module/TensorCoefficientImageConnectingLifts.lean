/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.TensorCoefficientImageConnectingValues

/-!
# Original individual lifts and zero reflection for image-row connecting maps

Every original x∈ker(i_C₂) has an individual middle tensor lift y. Its source
image lies in the actual range of f_N by original coefficient exactness. The
native boundary formula is independent of those choices. Boundary zero is
exactly the existence of a middle lift whose actual source image is zero.

No projectivity, global section, expected zero class or chart hypothesis is
introduced; the proof uses actual image-range quotient universal properties.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN u0 u1 u2 uH

namespace MathlibExt.TensorCoefficientImageRows

variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {N : Type uN} [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} [AddCommGroup C₀] [Module R C₀]
variable {C₁ : Type u1} [AddCommGroup C₁] [Module R C₁]
variable {C₂ : Type u2} [AddCommGroup C₂] [Module R C₂]

/-- Each original x∈ker(i_C₂) admits individual y,z with g_M(y)=x.val and
z∈range(f_N), z.val=i_C₁(y). Coefficient tensor surjectivity and the actual
last square/exactness earn these lifts, without a linear section premise.

Source: native tensor right exactness and original source/coefficients. -/
theorem tensorImageOriginalConnecting_individual_lifts
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
    (x : (i.rTensor C₂).ker) :
    ∃ y : M ⊗[R] C₁, ∃ z : (f.lTensor N).range,
      (g.lTensor M) y = x.val ∧ z.val = (i.rTensor C₁) y := by
  obtain ⟨y, hy⟩ := LinearMap.lTensor_surjective M hg x.val
  have hs := congrArg (fun h : M ⊗[R] C₁ →ₗ[R] N ⊗[R] C₂ => h y)
    (tensorImageSourceMap_last_square g i)
  have hz : (g.lTensor N) ((i.rTensor C₁) y) = 0 := by
    change (g.lTensor N) ((i.rTensor C₁) y) =
      (i.rTensor C₂) ((g.lTensor M) y) at hs
    rw [hs, hy]
    exact x.property
  obtain ⟨z₀, hz₀⟩ := (_root_.lTensor_exact N hfg hg _).mp hz
  exact ⟨y, ⟨(i.rTensor C₁) y, ⟨z₀, hz₀⟩⟩, hy, rfl⟩

/-- Two actual individual lift pairs for the same original class give the
same original image-quotient value. This is earned from native boundary values,
not an assumed choice-independent reader.

Source: the proved original individual-lift connecting formula. -/
theorem tensorImageOriginalConnecting_lift_independent
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
    (x : (i.rTensor C₂).ker) (y y' : M ⊗[R] C₁)
    (z z' : (f.lTensor N).range)
    (hy : (g.lTensor M) y = x.val) (hy' : (g.lTensor M) y' = x.val)
    (hz : z.val = (i.rTensor C₁) y) (hz' : z'.val = (i.rTensor C₁) y') :
    (tensorImageSourceMap f i).range.mkQ z = (tensorImageSourceMap f i).range.mkQ z' :=
  (tensorImageOriginalConnecting_eq.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i x y z hy hz).symm.trans
      (tensorImageOriginalConnecting_eq.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i x y' z' hy' hz')

/-- The original boundary vanishes exactly when x has an actual middle tensor
lift y with i_C₁(y)=0. The zero quotient relation removes an actual source
image-range element from an individual lift, preserving its final projection.

Source: native original boundary values and actual range-quotient zero detection. -/
theorem tensorImageOriginalConnecting_zero_iff_kernel_lift
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
    (x : (i.rTensor C₂).ker) :
    tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i x = 0 ↔
      ∃ y : M ⊗[R] C₁, (g.lTensor M) y = x.val ∧ (i.rTensor C₁) y = 0 := by
  constructor
  · intro hx
    obtain ⟨y, z, hy, hz⟩ := tensorImageOriginalConnecting_individual_lifts f g hfg hg i x
    have hq : (tensorImageSourceMap f i).range.mkQ z = 0 := by
      rw [← tensorImageOriginalConnecting_eq.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i x y z hy hz, hx]
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_eq_zero.mp hq
    have hwv : (i.rTensor C₁) w.val = z.val := congrArg Subtype.val hw
    refine ⟨y - w.val, ?_, ?_⟩
    · rw [map_sub, hy, tensorImageRow_zero f g hfg hg w, sub_zero]
    · rw [map_sub, hwv, hz, sub_self]
  · rintro ⟨y, hy, hiy⟩
    have hz : (0 : (f.lTensor N).range).val = (i.rTensor C₁) y := hiy.symm
    rw [tensorImageOriginalConnecting_eq.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i x y 0 hy hz, map_zero]

end MathlibExt.TensorCoefficientImageRows
