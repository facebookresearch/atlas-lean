/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopChainsMemNP

/-!
# Two-processor open-shop certificate tests

Zero durations allow starts at the deadline and empty intervals within another task, but do
not relax the machine injectivity or acyclicity requirements.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopChains

open MetaMathlibExt.BitstringEncoding

private def shop (es : List (ℕ × ℕ)) : TwoProcessorOpenShopChainsInstance :=
  ((2, [[2, 0], [0, 0]], 2), es)

private def times : List Row := [((0, 2), (1, 1)), ((2, 2), (2, 2))]

example : verify (bitEncode (shop [(0, 1)]), bitEncode times) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold Checks
  decide

-- Equal starts on the second machine fail, even though both tasks there have length zero.
example : verify (bitEncode (shop []),
    bitEncode ([((0, 2), (1, 1)), ((2, 2), (1, 1))] : List Row)) ≠ true := by
  rw [Ne, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold Checks
  decide

-- The all-zero job meets its own finish inequalities, but cannot precede itself.
example : verify (bitEncode (shop [(1, 1)]), bitEncode times) ≠ true := by
  rw [Ne, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold Checks
  decide

example : verify (bitEncode (shop [(0, 1), (0, 1)]), bitEncode times) ≠ true := by
  rw [Ne, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold Checks
  decide

example (w : List Bool) : verify ([true], w) = false := by
  have h : bitDecode (α := TwoProcessorOpenShopChainsInstance) [true] = none := rfl
  simp [verify, h]

example : twoProcessorOpenShopChainsDec ∈ Cslib.Complexity.NP := twoProcessorOpenShopChains_mem_NP

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopChains
