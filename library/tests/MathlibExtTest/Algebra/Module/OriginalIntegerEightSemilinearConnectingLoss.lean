/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExtTest.Algebra.Module.OriginalIntegerEightConnectingClass
public import MathlibExt.Algebra.Module.TensorImageSemilinearOriginalConnecting

/-!
# Actual noninvertible original connecting transport across integer cast

Keep σ:ℤ→ℤ/8 and the original integer-eight source and coefficient
pair. The target source and first coefficient map are zero over S=ℤ/8,
while its last coefficient map is the identity. The actual original
semilinear quotient comparison kills the nonzero original connecting
unit class, because the target first image is zero.

The same actual semilinear kernel map sends the original last unit to a
nonzero target kernel class. Target connecting sends that class to zero.
Thus the quotient comparison and target connecting are noninjective,
with actual original representatives. No ring-map injectivity, scalar
regularity transport, exact base change or expected comparison is assumed.

Source: original native connecting nonvanishing, actual semilinear
tensor maps, zero-image quotients and native tensor-unit values.
-/

public section

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExtTest.OriginalIntegerEightSemilinearConnectingLoss

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorImageSemilinearOriginalSquares
open MathlibExt.TensorImageSemilinearOriginalQuotients
open MathlibExt.TensorImageSemilinearOriginalConnecting
open MathlibExtTest.OriginalIntegerToModEightSemilinearData
open MathlibExtTest.OriginalIntegerEightConnectingClass

/-- Every actual target first-image element is zero, because its original
first coefficient map is the zero map over S.

Source: actual tensor-zero map and native image membership. -/
theorem targetEightFirstImage_zero (z : (targetEightZero.lTensor (ZMod 8)).range) : z = 0 := by
  apply Subtype.ext
  obtain ⟨w, hw⟩ := z.property
  have he : (0 : ZMod 8 ⊗[ZMod 8] ZMod 8) = z.val := by
    simpa only [targetEightZero, LinearMap.lTensor_zero, LinearMap.zero_apply] using hw
  exact he.symm

/-- Every original target image-quotient class is zero. This is the
specified target quotient, not a substituted expected zero object.

Source: original first-image zero and native quotient projection surjectivity. -/
theorem targetEightImageQuotient_zero
    (y : (targetEightZero.lTensor (ZMod 8)).range ⧸
      (tensorImageSourceMap targetEightZero targetEightZero).range) : y = 0 := by
  obtain ⟨z, rfl⟩ := (tensorImageSourceMap targetEightZero targetEightZero).range.mkQ_surjective y
  rw [targetEightFirstImage_zero, map_zero]

/-- The actual original semilinear quotient comparison is noninjective:
the nonzero original integer connecting unit has the same zero target
value as the original zero class.

Source: original nonzero connecting value and the actual zero target quotient. -/
theorem originalIntegerEight_semilinear_quotient_not_injective :
    ¬ Function.Injective (tensorImageSemilinearCokernelMap integerToEight
      originalIntegerEight targetEightZero originalIntegerEight targetEightZero
        integerCastSemilinear integerCastSemilinear integerCastSemilinear integerCastSemilinear
          integerCastEight_zero_square integerCastEight_zero_square) := by
  intro h
  have he := targetEightImageQuotient_zero
    (tensorImageSemilinearCokernelMap integerToEight
      originalIntegerEight targetEightZero originalIntegerEight targetEightZero
        integerCastSemilinear integerCastSemilinear integerCastSemilinear integerCastSemilinear
          integerCastEight_zero_square integerCastEight_zero_square
            (tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
              originalIntegerEight originalIntegerResidueEight originalIntegerEightResidue_exact
                originalIntegerResidueEight_surjective originalIntegerEight
                  originalIntegerEightLastKernelUnit))
  have hz : tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
      originalIntegerEight originalIntegerResidueEight originalIntegerEightResidue_exact
        originalIntegerResidueEight_surjective originalIntegerEight originalIntegerEightLastKernelUnit =
      0 := h (by simpa only [map_zero] using he)
  exact originalIntegerEightConnecting_unit_nonzero hz

/-- The actual semilinear kernel map transports the original last unit
to a specified target last kernel class. Its native tensor value is
the unit tensor1⊗1 over S.

Source: the actual original source square and native semilinear tensor map. -/
def transportedEightLastKernelUnit : (targetEightZero.rTensor (ZMod 8)).ker :=
  tensorImageSemilinearKernelMap integerToEight originalIntegerEight targetEightZero
    integerCastSemilinear integerCastSemilinear residueEightSemilinearIdentity
      integerCastEight_zero_square originalIntegerEightLastKernelUnit

/-- The actual transported target kernel class is nonzero. The native
left tensor-unit equivalence reads its original semilinear value as1
in S, without an assumed kernel-comparison isomorphism.

Source: actual raw tensor values and native TensorProduct.lid over S. -/
theorem transportedEightLastKernelUnit_nonzero : transportedEightLastKernelUnit ≠ 0 := by
  intro h
  have hv := congrArg (fun x : (targetEightZero.rTensor (ZMod 8)).ker =>
    TensorProduct.lid (ZMod 8) (ZMod 8) x.val) h
  have he : (1 : ZMod 8) = 0 := by
    simpa [transportedEightLastKernelUnit, tensorImageSemilinearKernelMap_value,
      originalIntegerEightLastKernelUnit, integerCastSemilinear, residueEightSemilinearIdentity,
      integerToEight] using hv
  norm_num at he

/-- Target native connecting is zero on every actual last kernel class,
since its original first-image quotient is zero.

Source: the actual zero target quotient and native original connecting map. -/
theorem targetEightConnecting_zero (x : (targetEightZero.rTensor (ZMod 8)).ker) :
    tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
      targetEightZero targetEightIdentity targetEightZeroIdentity_exact
        targetEightIdentity_surjective targetEightZero x = 0 :=
  targetEightImageQuotient_zero _

/-- The target connecting map is noninjective. Its actual nonzero
transported unit is killed, while the original source connecting unit
was nonzero before transport across the noninjective ring map.

Source: transported target kernel nonvanishing and original zero target connecting values. -/
theorem targetEightConnecting_not_injective :
    ¬ Function.Injective (tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
      targetEightZero targetEightIdentity targetEightZeroIdentity_exact
        targetEightIdentity_surjective targetEightZero) := by
  intro h
  have he := targetEightConnecting_zero transportedEightLastKernelUnit
  exact transportedEightLastKernelUnit_nonzero (h (by simpa only [map_zero] using he))

end MathlibExtTest.OriginalIntegerEightSemilinearConnectingLoss
