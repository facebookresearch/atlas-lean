/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.NatFrames

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

-- A zero-based lookup reads a rank, and an absent or malformed entry returns zero.
example : rankAt (bitEncode ([2, 3] : List ℕ)) 1 = 3 := by decide
example : rankAt (bitEncode ([2, 3] : List ℕ)) 2 = 0 := by decide
example : rankAt [true] 0 = 0 := by decide

-- A noncanonical payload for two is decoded rather than compared as raw bits.
example : bitDecode (delimit [false] ++ bitEncode ([1] : List ℕ)) = some ([2, 1] : List ℕ) := by
  exact (decode_nat_ends (bitDecode_bitEncode ([1] : List ℕ)) [false]).1
