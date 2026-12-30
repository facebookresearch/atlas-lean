/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UnitChainPacking.Encoder

open MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Karp

example : IsPolyTime (encodeChains 2) := poly_encodeChains 2

example : bitDecode (α := List ℕ × List (ℕ × ℕ) × ℕ) (encodeChains 2 (encodeE 3 [(0, 1)])) =
    some (chainInstance 2 3 [(0, 1)]) := by
  rw [encodeChains_encodeE, bitDecode_bitEncode]
