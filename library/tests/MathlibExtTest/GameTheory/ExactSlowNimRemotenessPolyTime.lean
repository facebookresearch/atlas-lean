/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.GameTheory.ExactSlowNimRemotenessPolyTime

/-!
# Tests for exact slow Nim remoteness on binary pile lists

The public complexity statement uses the binary encoding, including for the output. The two
three-pile examples check the computed value against Smith's remoteness.
-/

namespace MetaMathlibExt

example :
    letI : BitstringEncoding ℕ := exactSlowNimBinaryNatEncoding
    ComplexityTheory.IsPolyTime exactSlowNimRemotenessOfList := exactSlowNimRemoteness_isPolyTime

example : exactSlowNimRemotenessOfList [3, 3, 3] = 4 := by
  rw [← fastRemoteness_eq]
  decide +kernel

example : exactSlowNimRemotenessOfList [3, 5, 5] = 6 := by
  rw [← fastRemoteness_eq]
  decide +kernel

end MetaMathlibExt
