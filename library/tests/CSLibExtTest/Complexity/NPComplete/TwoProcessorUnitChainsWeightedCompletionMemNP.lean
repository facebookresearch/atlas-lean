/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsWeightedCompletionMemNP

/-!
# Tests for the unit-chain scheduling verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsWeightedCompletion

open MetaMathlibExt.BitstringEncoding

example : twoProcessorUnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  twoProcessorUnitChainsWeightedCompletion_mem_NP

-- Test the raw verifier through its specification, without evaluating its machine.
private theorem accepts (i : Input) (w : Witness) :
    verify (bitEncode i, bitEncode w) = true ↔ admissible i w := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
  exact circuit.spec (packed (bitDecode_bitEncode i) (bitDecode_bitEncode w))

-- No jobs: even the empty index range has its end marker.
example : verify (bitEncode ((2, [], 0, []) : Input),
    bitEncode (([0], [], []) : Witness)) = true := by
  rw [accepts]
  simp [admissible, sweep]

-- Two simultaneous starts followed by a successor. The zero-weight job still needs a slot.
private abbrev jobs : Input := (2, [(1, 7), (1, 0), (1, 9)], 25, [(0, 2)])

example : verify (bitEncode jobs, bitEncode (([0, 1, 2, 3], [0, 0, 1], [7, 0, 18]) : Witness)) =
    true := by
  rw [accepts]
  simp [admissible, sweep, constraints, direct, List.getD, List.sum_cons]

-- A forged product, though within budget, fails the local check.
example : verify (bitEncode jobs, bitEncode (([0, 1, 2, 3], [0, 0, 1], [7, 0, 9]) : Witness)) ≠
    true := by
  rw [Ne, accepts]
  simp [admissible, sweep, constraints, direct, List.getD, List.sum_cons]

-- Omitting a job from the index sweep cannot hide a forged cost.
example : verify (bitEncode jobs, bitEncode (([0, 1, 3], [0, 0, 1], [7, 0, 9]) : Witness)) ≠
    true := by
  rw [Ne, accepts]
  simp [admissible, sweep, constraints, direct, List.getD, List.sum_cons]

-- Three distinct jobs cannot share a slot, even when the whole schedule costs zero.
example : verify (bitEncode ((2, [(1, 0), (1, 0), (1, 0)], 0, []) : Input),
    bitEncode (([0, 1, 2, 3], [0, 0, 0], [0, 0, 0]) : Witness)) ≠ true := by
  rw [Ne, accepts]
  simp [admissible, sweep, constraints, direct, List.getD, List.sum_cons]

-- A fork is not a disjoint union of chains.
example : verify (bitEncode ((2, [(1, 0), (1, 0), (1, 0)], 0, [(0, 1), (0, 2)]) : Input),
    bitEncode (([0, 1, 2, 3], [0, 1, 1], [0, 0, 0]) : Witness)) ≠ true := by
  rw [Ne, accepts]
  simp [admissible, sweep, constraints, direct, List.getD, List.sum_cons]

example (x : Bits) : verify (x, [true]) = false := by
  have h : bitDecode (α := Witness) [true] = none := rfl
  simp [verify, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsWeightedCompletion
