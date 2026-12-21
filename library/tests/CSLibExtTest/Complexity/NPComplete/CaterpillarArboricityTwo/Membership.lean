/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.CaterpillarArboricityTwo.Membership

/-!
# Tests for the caterpillar arboricity verifier

Split a triangle plus one isolated vertex into a path and an edge. Check both the
rank conditions and the treatment of malformed inputs and certificates.
-/

namespace CSLibExtTest.Complexity.NPComplete.CaterpillarArboricityTwo

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo

private def triangle : CaterpillarArboricityTwoInstance := (4, [(0, 1), (1, 2), (2, 0)])

private def witness : Cert := (triangle.2, [(0, 1, 1), (1, 2, 2)], [(0, 2, 0)])

-- The input edge `(2, 0)` appears reversed in the second forest.
example : verify (bitEncode triangle, bitEncode witness) = true := by decide

example : caterpillarArboricityTwoDec (bitEncode triangle) = true := by
  classical
  simp only [caterpillarArboricityTwoDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact check_sound (c := witness) (by decide)

-- One edge assigned twice, or left unassigned.
example : check triangle (triangle.2, witness.2.1, [(0, 2, 0), (1, 2, 0)]) = false := by decide
example : check triangle (triangle.2, witness.2.1, []) = false := by decide

-- A directed cycle, a fork and two incoming spine edges fail the pair checks.
example : valid [(0, 1, 1), (1, 2, 2), (2, 0, 3)] = false := by decide
example : valid [(0, 1, 0), (0, 2, 0)] = false := by decide
example : valid [(0, 2, 1), (1, 2, 1)] = false := by decide
example : valid [(0, 2, 0), (1, 2, 0), (3, 2, 1)] = true := by decide

-- Empty graph, invalid framing and repeated undirected edges.
example : check (0, []) ([], [], []) = true := by decide
example : verify (bitEncode triangle, []) = false := by decide
example : caterpillarArboricityTwoDec [true] = false := by
  have h : bitDecode (α := CaterpillarArboricityTwoInstance) [true] = none := rfl
  simp [caterpillarArboricityTwoDec, h]

example : caterpillarArboricityTwoDec
    (bitEncode ((2, [(0, 1), (1, 0)]) : CaterpillarArboricityTwoInstance)) = false := by
  classical
  simp [caterpillarArboricityTwoDec, WellFormed]

example : caterpillarArboricityTwoDec ∈ Cslib.Complexity.NP := caterpillarArboricityTwo_mem_NP

end CSLibExtTest.Complexity.NPComplete.CaterpillarArboricityTwo
