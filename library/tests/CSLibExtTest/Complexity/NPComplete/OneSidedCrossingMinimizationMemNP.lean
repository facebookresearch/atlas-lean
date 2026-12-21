/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.OneSidedCrossingMinimizationMemNP

/-!
# One-sided crossing minimization: verifier tests
-/

namespace CSLibExtTest.Complexity.NPComplete.OneSidedCrossingMinimizationMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.OneSidedCrossingMinimization

example : oneSidedCrossingMinimizationDec ∈ Cslib.Complexity.NP :=
  oneSidedCrossingMinimization_mem_NP

private def drawing (k : ℕ) : OneSidedCrossingMinimizationInstance :=
  ([7, 2], [3, 9], [(7, 9), (2, 3)], k)

-- The ordered pair is counted once, not twice. Reversing the free layer removes it.
example : crossings [7, 2] [3, 9] [(7, 9), (2, 3)] = 1 := by decide
example : crossings [7, 2] [9, 3] [(7, 9), (2, 3)] = 0 := by decide
example : crossings [7, 2] [3, 9] [(7, 3), (7, 9), (2, 9)] = 0 := by decide

private def witness : Certificate := ([3, 9], positions 2, [((7, 9), (2, 3))])

example : verify (bitEncode (drawing 1), bitEncode witness) = true := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
    checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : check (drawing 0) witness = false := by decide
example : check (drawing 0) ([9, 3], positions 2, []) = true := by decide

-- Dropping the crossing, inventing an out-of-range position, repeating a vertex, and
-- repeating an edge cannot make a certificate pass.
example : check (drawing 1) ([3, 9], positions 2, []) = false := by decide
example : check (drawing 1) ([3, 9], (0, 2) :: positions 2, []) = false := by decide
example : check (drawing 1) ([3, 3], positions 2, []) = false := by decide
example : check ([7], [3], [(7, 3), (7, 3)], 0) ([3], positions 1, []) = false := by decide

-- Malformed input versus the empty graph.
example : verify ([], []) = false := by decide
example : check ([], [], [], 0) ([], [], []) = true := by decide

end CSLibExtTest.Complexity.NPComplete.OneSidedCrossingMinimizationMemNP
