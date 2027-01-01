/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Numerical.Binary32NormalRounding

/-! Applications of the binary32 packing, unpacking and rounding lemmas to small cases. -/

namespace Float32.Model.NormalRoundingTests

open Cslib.Algorithms.Lean.FloatingPoint Float.Model Float.Model.UnpackedFloat

-- A negative sign is read back from its bit.
example : Sign.ofBitVec Sign.negative.toBitVec = .negative :=
  sign_ofBitVec_toBitVec _

-- The sign bit of a packed negative binary32 encoding is `1`.
example (ev : BitVec Format.binary32.exponentBits)
    (mv : BitVec Format.binary32.mantissaBitsWithoutImplicit) :
    UnpackedFloat.unpackSign (UnpackedFloat.packComponents Format.binary32 .negative ev mv) = 1#1 :=
  unpackSign_packComponents

-- The least positive normal number, `2 ^ 23 * 2 ^ (-149) = 2 ^ (-126)`, packs to a finite
-- encoding with that value.
example : (Float32.Model.pack (.finite .positive (2 ^ 23) (-149) (by decide))).toRat? =
    some ((2 : ℚ) ^ (-126 : ℤ)) := by
  rw [toRat?_pack_normal32 _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  norm_num [Sign.apply]

-- A finite encoding whose exponent is not the least one has a normal significand.
example (f : Float32.Model) (s : Sign) (m : ℕ) (e : ℤ) (hm : 0 < m)
    (hu : f.unpack = .finite s m e hm) (he : e ≠ -149) : 2 ^ 23 ≤ m :=
  (unpack_finite_bounds32 f s m e hm hu).2.2.2.resolve_right he

-- Normalized, the least positive normal number `1 * 2 ^ (-126)` has the least exponent.
example : -149 ≤ ((1 : ℕ).log2 : ℤ) + (-126) - 23 ∧ ((1 : ℕ).log2 : ℤ) + (-126) - 23 ≤ 104 :=
  normal_exponent_bounds32 1 (by decide) (-126) (by norm_num) (by norm_num)

-- Rounding `2 ^ 23 * 2 ^ (-149)` to binary32 gives an encoding of `fl 24 (2 ^ (-126))`.
example : (Float32.Model.pack
      (roundWithAccuracy Format.binary32 .positive (2 ^ 23) (-149) .exact)).toRat? =
    some (fl 24 ((2 : ℚ) ^ (-126 : ℤ))) := by
  rw [roundWithAccuracy_normal32 _ _ _ (by decide) (by norm_num) (by norm_num)]
  norm_num [Sign.apply]

end Float32.Model.NormalRoundingTests
