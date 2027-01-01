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
for the exact budget fails at a smaller budget, without one of its edges and with an incorrect rank.
Repeated entries and entries that are not edges of the instance do not change the result.
-/

namespace CSLibExtTest.Complexity.NPComplete.SteinerTreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SteinerTree

private def path (k : ℕ) : SteinerTreeInstance := (4, [(0, 1, 2), (2, 1, 3)], [0, 2], k)

private def ranks (d : ℕ) : Ranks := [(0, 0), (1, 1), (2, d)]

private theorem path_ok : check (path 5, [(0, 1, 2), (2, 1, 3)], ranks 2) = true := by
  decide +kernel

example : check (path 4, [(0, 1, 2), (2, 1, 3)], ranks 2) = false := by decide +kernel
example : check (path 5, [(0, 1, 2)], ranks 2) = false := by decide +kernel
example : check (path 5, [(0, 1, 2), (2, 1, 3)], ranks 1) = false := by decide +kernel
example : check (path 5, [(2, 1, 3), (0, 2, 1), (0, 1, 2), (0, 1, 2)], ranks 2) = true := by
  decide +kernel
example : check (path 5, [(0, 2, 1), (0, 1, 2)], ranks 2) = false := by decide +kernel

example : steinerTreeDec (bitEncode (path 5)) = true := by
  classical
  simp only [steinerTreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact sound path_ok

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
example : steinerTreeDec (delimit (bitEncode 3) ++ (delimit [] ++ (delimit repeated ++ []))) =
    false := by
  classical
  have h : bitDecode (α := SteinerTreeInstance)
      (delimit (bitEncode 3) ++ (delimit [] ++ (delimit repeated ++ []))) =
        some (3, [], [2, 2], 0) := by decide +kernel
  simp only [steinerTreeDec, h]
  simp [WellFormed]

example : check ((3, [], [2, 2], 0), [], [(2, 0)]) = false := by decide +kernel
example : check ((3, [], [2], 0), [], [(2, 0)]) = true := by decide +kernel

example : steinerTreeDec [true] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [steinerTreeDec, h]

example : steinerTreeDec ∈ Cslib.Complexity.NP := steinerTree_mem_NP

end CSLibExtTest.Complexity.NPComplete.SteinerTreeMemNP
