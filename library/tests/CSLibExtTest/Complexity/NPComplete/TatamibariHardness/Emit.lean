/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Emit
import MathlibExt.Computability.TuringMachine.Composition

open MetaMathlibExt.Complexity.NPComplete.Tatamibari Block
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

-- Unmarked cells do not produce any triple in the encoded list.
example : bitEncode (puzzle 1 3 (fun _ c => c == 1)) =
    bitEncode ((1, 3, [(0, 1, 1)]) : TatamibariInstance) := by
  rfl

-- Empty input produces an encoded board, even with no unary separators.
example : bitDecode (emit []) = some (board 0 (polarity 0 (matrixBit [])) 0).enclosed :=
  bitDecode_bitEncode _

-- Variable loop bounds and a test that depends on both indices.
example {r c : List Bool → ℕ} (hr : PolyCount r) (hc : PolyCount c) :
    IsPolyTime fun w => bitEncode (puzzle (r w) (c w) (fun y x => decide (y = x))) :=
  puzzle_poly hr hc (fun _ y x => decide (y = x))
    ((PolyCount.length (FrameLoop.polyAfterFrame.comp FrameLoop.polyFirstFrame)).eq
      (PolyCount.length FrameLoop.polyFirstFrame))
