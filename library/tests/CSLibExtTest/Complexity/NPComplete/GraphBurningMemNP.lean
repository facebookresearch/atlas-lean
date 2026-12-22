/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.GraphBurningMemNP

/-!
# GRAPH BURNING verifier tests

The checks use sparse certificates, including an edge with both endpoints recorded and an
isolated vertex with its own implicit ignition. They also probe invalid times and counts.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphBurningMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphBurning

example : graphBurningDec ∈ Cslib.Complexity.NP := graphBurning_mem_NP

-- The first ignition spreads across the edge. The second round is free for vertex 2.
example : verify (bitEncode ((3, [(1, 0)], 2) : GraphBurningInstance),
    bitEncode (([(1, 0)], [(0, 0), (1, 1)], [(0, 0)], 2, 1, 1) : Certificate)) = true := by
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- One explicit record still suffices for exponentially many isolated vertices.
example : check (2 ^ 60) [] (2 ^ 60) [] [(0, 0)] [(0, 0)] 1 (2 ^ 60 - 1) 1 = true := by
  decide

-- With only two rounds for three isolated vertices, the explicit ignition has no budget.
example : check 3 [] 2 [] [(0, 0)] [(0, 0)] 1 2 0 = false := by
  decide

-- Claiming one implicit ignition too few does not pass the vertex count check.
example : check 4 [(0, 1)] 2 [(0, 1)] [(0, 0), (1, 1)] [(0, 0)] 2 1 1 = false := by
  decide

-- Two distinct vertices cannot be lit in the same round.
example : check 2 [] 2 [] [(0, 0), (1, 0)] [(0, 0), (1, 0)] 2 0 2 = false := by
  decide

-- A pair of adjacent vertices cannot justify each other at equal times.
example : check 2 [(0, 1)] 2 [(0, 1)] [(0, 1), (1, 1)] [] 2 0 2 = false := by
  decide

-- A repeated row cannot count twice towards the number of recorded vertices.
example : check 3 [] 2 [] [(0, 0), (0, 0)] [(0, 0)] 2 1 1 = false := by
  decide

-- Neither the instance nor the certificate can be a truncated frame.
example (w : List Bool) : verify ([true], w) = false := by
  have hx : bitDecode (α := GraphBurningInstance) [true] = none := rfl
  simp [verify, hx]

example (x : List Bool) : verify (x, [true]) = false := by
  have hw : bitDecode (α := Certificate) [true] = none := rfl
  simp [verify, hw]

end CSLibExtTest.Complexity.NPComplete.GraphBurningMemNP
