/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.InformationRetrieval.VariableByte

/-! # Variable-byte encoding and decoding at word boundaries -/

open Cslib.InformationRetrieval.VB

example : digits 0 = [0] ∧ encodeList [] = [] ∧ decodeList [] = some [] ∧
    decodePosList [] = some [] := by decide +kernel

-- Crossing a power of 128 adds a digit at the front, not after the terminator.
example : encodeList [127, 128, 16384] = [255, 1, 128, 1, 0, 128] := by decide +kernel

example : decodeOne [128] = some (0, []) ∧ decodeOne [0, 129] = some (1, []) ∧
    decodeOne [1, 128, 129] = some (128, [129]) := by decide +kernel

-- Reject a zero word even after a positive one, but keep leading zeros in a positive word.
example : decodeList [129, 128] = some [1, 0] ∧ decodePosList [128] = none ∧
    decodePosList [129, 128] = none ∧ decodePosList [0, 129] = some [1] := by decide +kernel

example : decodeOne [] = none ∧ decodeList [129, 1] = none ∧
    decodePosList [129, 1] = none := by decide +kernel

example : (encode 128).length ≤ 3 := by
  exact encode_minimal 128 (s := [0, 1, 128, 255]) (t := [255]) (by decide +kernel)

example (k : ℕ) : decodePosList (List.replicate k 0 ++ [129, 130]) = some [1, 2] := by
  rw [decodePosList_leading_zeros k (s := [129, 130]) (by decide)]
  decide +kernel
