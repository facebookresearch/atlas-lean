/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SteinerTreeMemNP

/-!
# Tests for Steiner tree membership

The path from `0` to `2` uses a nonterminal and traverses one edge in reverse. A certificate
for the exact budget fails at a smaller budget and with an incorrect suffix sum or rank.
-/

namespace CSLibExtTest.Complexity.NPComplete.SteinerTreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SteinerTree

private def path (k : ℕ) : SteinerTreeInstance := (4, [(0, 1, 2), (2, 1, 3)], [0, 2], k)

private def witness (s d : ℕ) : Cert :=
  ((2, [0, 1]), (2, [0, 1]), [(5, 0, 1, 2), (s, 2, 1, 3)], [(0, 0), (1, 1), (2, d)])

private theorem path_ok : verify (bitEncode (path 5), bitEncode (witness 3 2)) = true := by
  decide +kernel

example : verify (bitEncode (path 4), bitEncode (witness 3 2)) = false := by decide +kernel
example : verify (bitEncode (path 5), bitEncode (witness 2 2)) = false := by decide +kernel
example : verify (bitEncode (path 5), bitEncode (witness 3 1)) = false := by decide +kernel

example : steinerTreeDec (bitEncode (path 5)) = true := by
  classical
  simp only [steinerTreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact sound (bitDecode_bitEncode _) path_ok

-- Empty terminal sets and an isolated singleton need no edges.
example : steinerTreeDec (bitEncode ((0, [], [], 0) : SteinerTreeInstance)) = true := by
  classical
  simp [steinerTreeDec, WellFormed, SteinerTreeFeasible]

example : steinerTreeDec (bitEncode ((2, [], [1], 0) : SteinerTreeInstance)) = true := by
  classical
  simp [steinerTreeDec, WellFormed, SteinerTreeFeasible]

-- Neither reversing an edge nor changing its weight permits a second occurrence.
example : steinerTreeDec (bitEncode ((2, [(0, 1, 1), (1, 0, 2)], [], 3) :
    SteinerTreeInstance)) = false := by
  classical
  simp [steinerTreeDec, WellFormed]

-- The terminal at position one is a second spelling of the terminal at position zero.
private def repeated : List Bool := delimit [false, true] ++ delimit [false]

example : bitDecode (α := List ℕ) repeated = some [2, 2] := by decide +kernel
example : pairRaw distinct repeated (bitEncode (indices 2)) = false := by decide +kernel

-- An index list cannot hide the repetition by checking the first position twice.
example : pairRaw distinct repeated (bitEncode ((2, [0, 0]) : Index)) = false := by decide +kernel

example : steinerTreeDec [true] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [steinerTreeDec, h]

example : steinerTreeDec ∈ Cslib.Complexity.NP := steinerTree_mem_NP

end CSLibExtTest.Complexity.NPComplete.SteinerTreeMemNP
