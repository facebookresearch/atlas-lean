/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ErasedFairBitDistortion

open InformationTheory Real

-- At erasure probability one half and minimum distortion one quarter,
-- the visible bits need half a bit per source symbol, even without decoder side information.
example : finiteRateDistortion (erasedFairBitLaw (1 / 2) (by constructor <;> norm_num))
    erasureSurrogateDistortion (1 / 4) = ENNReal.ofReal (1 / 2) := by
  rw [erased_fair_bit_distortion (1 / 2) (1 / 4) (by constructor <;> norm_num)
    (by constructor <;> norm_num)]
  congr 1
  have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  norm_num
