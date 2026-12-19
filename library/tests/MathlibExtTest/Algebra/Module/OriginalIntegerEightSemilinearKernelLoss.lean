/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExtTest.Algebra.Module.OriginalIntegerEightSemilinearConnectingLoss
public import MathlibExt.Algebra.Module.TensorImageSemilinearConnectingKernels

/-!
# A genuine failure of surjectivity on original connecting kernels

Keep the noninjective original ring map σ:ℤ→ℤ/8 and original integer
and target zero-identity coefficient data. The raw tensor-kernel map κ
is injective in this particular model, earned from its actual source
and target tensor-unit values. No injectivity of σ is assumed.

The transported last unit is a nonzero target connecting-kernel class,
while the original last unit had nonzero connecting value. Therefore
the actual map ker(D_R)→ker(D_S) is not surjective: an original preimage
would have to equal that last unit by the earned κ-injectivity. This is
an obstruction for an actual kernel comparison, rather than a supplied
expected isomorphism or faithful-reader hypothesis.

Source: original native connecting values, actual semilinear tensor
unit square and earned original connecting-kernel restriction.
-/

public section

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExtTest.OriginalIntegerEightSemilinearKernelLoss

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorImageSemilinearOriginalSquares
open MathlibExt.TensorImageSemilinearConnectingKernels
open MathlibExtTest.OriginalIntegerToModEightSemilinearData
open MathlibExtTest.OriginalIntegerEightConnectingClass
open MathlibExtTest.OriginalIntegerEightSemilinearConnectingLoss

/-- The actual semilinear tensor map commutes with the native unit
equivalences. On m⊗c this is the literal equality
\(\sigma(m)c=mc\) in the original residue ring.

Source: native tensor-map and tensor-unit values, with actual integer scalar multiplication. -/
theorem integerEightSemilinear_tensor_unit_square :
    (TensorProduct.lid (ZMod 8) (ZMod 8)).toLinearMap.comp
      (TensorProduct.map integerCastSemilinear residueEightSemilinearIdentity) =
    residueEightSemilinearIdentity.comp (TensorProduct.lid ℤ (ZMod 8)).toLinearMap := by
  apply TensorProduct.ext
  intro m c
  have h : integerToEight m * c = m • c := by
    simp only [integerToEight, zsmul_eq_mul]
  simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lid_tmul,
    integerCastSemilinear, residueEightSemilinearIdentity] using h

/-- The actual raw tensor-kernel map κ is injective in this model.
The proof reads its original values through the native unit equivalences,
which agree by the preceding actual tensor square.

Source: native tensor-unit injectivity and actual semilinear kernel-map values. -/
theorem integerEightSemilinear_kernelMap_injective :
    Function.Injective (tensorImageSemilinearKernelMap integerToEight
      originalIntegerEight targetEightZero integerCastSemilinear integerCastSemilinear
        residueEightSemilinearIdentity integerCastEight_zero_square) := by
  intro x y h
  have he := congrArg (fun z : (targetEightZero.rTensor (ZMod 8)).ker =>
    TensorProduct.lid (ZMod 8) (ZMod 8) z.val) h
  have hx : TensorProduct.lid (ZMod 8) (ZMod 8)
      (tensorImageSemilinearKernelMap integerToEight originalIntegerEight targetEightZero
        integerCastSemilinear integerCastSemilinear residueEightSemilinearIdentity
          integerCastEight_zero_square x).val = TensorProduct.lid ℤ (ZMod 8) x.val := by
    rw [tensorImageSemilinearKernelMap_value]
    exact LinearMap.congr_fun integerEightSemilinear_tensor_unit_square x.val
  have hy : TensorProduct.lid (ZMod 8) (ZMod 8)
      (tensorImageSemilinearKernelMap integerToEight originalIntegerEight targetEightZero
        integerCastSemilinear integerCastSemilinear residueEightSemilinearIdentity
          integerCastEight_zero_square y).val = TensorProduct.lid ℤ (ZMod 8) y.val := by
    rw [tensorImageSemilinearKernelMap_value]
    exact LinearMap.congr_fun integerEightSemilinear_tensor_unit_square y.val
  apply Subtype.ext
  exact (TensorProduct.lid ℤ (ZMod 8)).injective (hx.symm.trans (he.trans hy))

/-- The transported actual last unit lies in the target connecting
kernel, with its native zero connecting value as the membership proof.
The underlying target last kernel class remains the nonzero original one.

Source: actual target connecting zero and the specified transported unit. -/
def transportedEightConnectingKernelUnit :
    (tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
      targetEightZero targetEightIdentity targetEightZeroIdentity_exact
        targetEightIdentity_surjective targetEightZero).ker :=
  ⟨transportedEightLastKernelUnit, targetEightConnecting_zero transportedEightLastKernelUnit⟩

/-- The actual semilinear connecting-kernel map is not surjective.
The specified transported unit has no original zero-connecting preimage,
by earned raw kernel-map injectivity and nonzero original connecting value.

Source: actual connecting-kernel values, the native tensor-unit square and original nonvanishing. -/
theorem integerEightSemilinear_connectingKernelMap_not_surjective :
    ¬ Function.Surjective (tensorImageSemilinearConnectingKernelMap.{0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0} integerToEight
        originalIntegerEight originalIntegerResidueEight originalIntegerEightResidue_exact
          originalIntegerResidueEight_surjective targetEightZero targetEightIdentity
            targetEightZeroIdentity_exact targetEightIdentity_surjective
              originalIntegerEight targetEightZero integerCastSemilinear integerCastSemilinear
                integerCastSemilinear integerCastSemilinear residueEightSemilinearIdentity
                  integerCastEight_zero_square integerResidueEight_identity_square
                    integerCastEight_zero_square) := by
  intro h
  obtain ⟨x, hx⟩ := h transportedEightConnectingKernelUnit
  have hv := congrArg Subtype.val hx
  have hk : tensorImageSemilinearKernelMap integerToEight originalIntegerEight targetEightZero
      integerCastSemilinear integerCastSemilinear residueEightSemilinearIdentity
        integerCastEight_zero_square x.val =
    tensorImageSemilinearKernelMap integerToEight originalIntegerEight targetEightZero
      integerCastSemilinear integerCastSemilinear residueEightSemilinearIdentity
        integerCastEight_zero_square originalIntegerEightLastKernelUnit := by
    simpa only [tensorImageSemilinearConnectingKernelMap_value,
      transportedEightConnectingKernelUnit, transportedEightLastKernelUnit] using hv
  have he := integerEightSemilinear_kernelMap_injective hk
  have hz : tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
      originalIntegerEight originalIntegerResidueEight originalIntegerEightResidue_exact
        originalIntegerResidueEight_surjective originalIntegerEight originalIntegerEightLastKernelUnit =
      0 := by
    rw [← he]
    exact x.property
  exact originalIntegerEightConnecting_unit_nonzero hz

end MathlibExtTest.OriginalIntegerEightSemilinearKernelLoss
