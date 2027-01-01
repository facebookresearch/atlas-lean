/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PancakeFlipping.Membership

/-!
# The verifier on encoded instances

Check membership and the decision at zero and one allowed flips for the
same permutation.
-/

open MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

example : pancakeFlippingDec ∈ MetaMathlibExt.ComplexityTheory.NP := membership

example : pancakeFlippingDec
    (MetaMathlibExt.BitstringEncoding.bitEncode (([2, 1], 1) : PancakeFlippingInstance)) := by
  classical
  unfold pancakeFlippingDec
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  apply decide_eq_true
  exact verify_sound (rs := [2]) (by decide)

example : pancakeFlippingDec
    (MetaMathlibExt.BitstringEncoding.bitEncode (([2, 1], 0) : PancakeFlippingInstance)) =
      false := by
  classical
  unfold pancakeFlippingDec
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  simp [PancakeFlippingFeasible, List.range'_succ]
