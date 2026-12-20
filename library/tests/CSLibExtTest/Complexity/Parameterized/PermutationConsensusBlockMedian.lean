/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian
import CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.VerifierSpec

/-! Regression tests for the concrete three-input block-interchange median verifier. -/

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PermutationConsensus
open Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Witness
open Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine

private def seed : List ℕ := [1, 2, 3]
private def center : List ℕ := [2, 1, 3]
private def swapFirst : Pieces := ⟨[], [1], [], [2], [3]⟩
private def swapBack : Pieces := ⟨[], [2], [], [1], [3]⟩

private def witness : Certificate := ⟨seed, [swapFirst], [], [swapBack], [swapBack]⟩
private def instanceBits (limit : ℕ) : List Bool := bitEncode (([center, seed, seed], limit) : Instance)

-- The seed-to-center move is free. Both later copies of the center are restored
-- independently, so the two identical return moves cost two units in total.
example : MachineSpec.check (instanceBits 2) (encodeCert witness) = true := by decide
example : MachineSpec.check (instanceBits 1) (encodeCert witness) = false := by decide
example : language (.moves .blockInterchange) .median (some 3) (instanceBits 2) = true :=
  MachineAdequacy.sound (w := encodeCert witness) (by decide)

-- The standard decoder allows a noncanonical word for the binary threshold 2.
example : MachineSpec.check (delimit (bitEncode [center, seed, seed]) ++ [false])
    (encodeCert witness) = true := by decide

-- A locally legal trace with the wrong endpoint does not prove the claim.
example : MachineSpec.check (instanceBits 2)
    (encodeCert { witness with toThird := [] }) = false := by decide

-- A five-piece record that leaves a swapped block empty is not a move.
example : MachineSpec.check (instanceBits 2)
    (encodeCert { witness with toCenter := [⟨[1], [], [], [2], [3]⟩] }) = false := by decide

example : MachineSpec.check (instanceBits 2) (encodeCert witness ++ [true]) = false := by decide
example : MachineSpec.check (bitEncode (([seed, seed], 0) : Instance))
    (encodeCert witness) = false := by decide

example : MachineSpec.check (bitEncode (([[], [], []], 0) : Instance))
    (encodeCert ⟨[], [], [], [], []⟩) = true := by decide
