/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExtTest.Algebra.Module.OriginalIntegerToModEightSemilinearData
public import MathlibExt.Algebra.Module.TensorCoefficientImageConnectingValues

/-!
# A nonzero original eight-integer native connecting class

Keep the original integer source i=8 and exact coefficient pair
ℤ --8→ ℤ → ℤ/8. The original last tensor-kernel unit has middle lift
1⊗1 over ℤ. Its actual first image is f_ℤ(1⊗1), read by the native
tensor unit equivalence as8. The original native connecting value is
the class of this image in T=range(f_ℤ)/range(imageMap_i).

This class is nonzero: a zero class would have an original source-image
lift whose tensor-unit value makes64 divide8. The contradiction retains
the literal original image and quotient, without a faithful-reader or
expected connecting isomorphism premise.

Source: original individual lift formula, native tensor scalar maps,
actual quotient-zero membership and integer divisibility.
-/

public section

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExtTest.OriginalIntegerEightConnectingClass

open MathlibExt.TensorCoefficientImageRows
open MathlibExtTest.OriginalIntegerToModEightSemilinearData

/-- The original unit middle lift is the actual pure tensor1⊗1 over ℤ.

Source: native integer tensor product. -/
def originalIntegerEightMiddleUnit : ℤ ⊗[ℤ] ℤ := (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)

/-- The original first image is f_ℤ(1⊗1), with its actual native image
membership. No representative is selected through an inverse chart.

Source: the original coefficient-eight tensor map and range membership. -/
def originalIntegerEightFirstImage : (originalIntegerEight.lTensor ℤ).range :=
  ⟨originalIntegerEight.lTensor ℤ originalIntegerEightMiddleUnit,
    originalIntegerEightMiddleUnit, rfl⟩

/-- The actual first image has tensor-unit value8.

Source: native scalar tensor-map law and original tensor unit equivalence. -/
theorem originalIntegerEightFirstImage_unit_value :
    TensorProduct.lid ℤ ℤ originalIntegerEightFirstImage.val = 8 := by
  simp [originalIntegerEightFirstImage, originalIntegerEight, originalIntegerEightMiddleUnit,
    LinearMap.lTensor_smul, LinearMap.lTensor_id, zsmul_eq_mul]

/-- The original middle lift and actual first image give the native
connecting value of the original last unit. The sign and specified
quotient are exactly those of the original native class computation.

Source: the actual original connecting formula with its original two lifts. -/
theorem originalIntegerEightConnecting_unit_value :
    tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
      originalIntegerEight originalIntegerResidueEight originalIntegerEightResidue_exact
        originalIntegerResidueEight_surjective originalIntegerEight originalIntegerEightLastKernelUnit =
      (tensorImageSourceMap originalIntegerEight originalIntegerEight).range.mkQ
        originalIntegerEightFirstImage := by
  apply tensorImageOriginalConnecting_eq _ _ _ _ _ _ originalIntegerEightMiddleUnit
    originalIntegerEightFirstImage
  · simp [originalIntegerEightMiddleUnit, originalIntegerResidueEight,
      originalIntegerEightLastKernelUnit]
  · change originalIntegerEight.lTensor ℤ originalIntegerEightMiddleUnit =
      originalIntegerEight.rTensor ℤ originalIntegerEightMiddleUnit
    rw [originalIntegerEight, LinearMap.lTensor_smul, LinearMap.lTensor_id,
      LinearMap.rTensor_smul, LinearMap.rTensor_id]

/-- The original first-image quotient class is nonzero. A zero class
would give an original image-source representative whose native unit
value makes64 divide8, which is false in ℤ.

Source: actual quotient-zero membership, original image values and integer divisibility. -/
theorem originalIntegerEightFirstImage_quotient_nonzero :
    (tensorImageSourceMap originalIntegerEight originalIntegerEight).range.mkQ
      originalIntegerEightFirstImage ≠ 0 := by
  intro h
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_eq_zero.mp h
  obtain ⟨u, hu⟩ := w.property
  have hv := congrArg Subtype.val hw
  have hm : originalIntegerEight.rTensor ℤ w.val = originalIntegerEightFirstImage.val :=
    (tensorImageSourceMap_value originalIntegerEight originalIntegerEight w).symm.trans hv
  have ht : originalIntegerEight.rTensor ℤ (originalIntegerEight.lTensor ℤ u) =
      originalIntegerEightFirstImage.val :=
    (congrArg (originalIntegerEight.rTensor ℤ) hu).trans hm
  rw [originalIntegerEight, LinearMap.lTensor_smul, LinearMap.lTensor_id,
    LinearMap.rTensor_smul, LinearMap.rTensor_id] at ht
  change (8 : ℤ) • ((8 : ℤ) • u) = originalIntegerEightFirstImage.val at ht
  have he := congrArg (TensorProduct.lid ℤ ℤ) ht
  rw [map_smul, map_smul, originalIntegerEightFirstImage_unit_value] at he
  have h8 : (8 : ℤ) = (8 * 8) * TensorProduct.lid ℤ ℤ u := by
    simpa only [zsmul_eq_mul, mul_assoc] using he.symm
  have h64 : (8 * 8 : ℤ) = 64 := by norm_num
  rw [h64] at h8
  have hd : (64 : ℤ) ∣ 8 := ⟨TensorProduct.lid ℤ ℤ u, h8⟩
  norm_num at hd

/-- The actual original native connecting unit value is nonzero.
This is an original class before the noninjective ring transport.

Source: the original lift formula and proved first-image quotient nonvanishing. -/
theorem originalIntegerEightConnecting_unit_nonzero :
    tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
      originalIntegerEight originalIntegerResidueEight originalIntegerEightResidue_exact
        originalIntegerResidueEight_surjective originalIntegerEight originalIntegerEightLastKernelUnit ≠ 0 := by
  rw [originalIntegerEightConnecting_unit_value]
  exact originalIntegerEightFirstImage_quotient_nonzero

end MathlibExtTest.OriginalIntegerEightConnectingClass
