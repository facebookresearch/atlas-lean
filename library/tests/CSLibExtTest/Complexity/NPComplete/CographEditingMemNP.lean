/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CographEditingMemNP

/-!
# COGRAPH EDITING: tests of the NP verifier

Exercise both kinds of edit, both orientations, the budget and the decoding guards.
-/

namespace CSLibExtTest.Complexity.NPComplete.CographEditingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CographEditing

example : cographEditingDec ∈ Cslib.Complexity.NP := cographEditing_mem_NP

private abbrev path (k : ℕ) : CographEditingInstance := (4, [(1, 0), (1, 2), (3, 2)], k)

-- The mixed orientations do not hide the induced path.
example : verify (bitEncode (path 1), []) = false := by
  decide +kernel

-- Closing the path into a cycle and removing the middle edge both work.
example : verify (bitEncode (path 1), bitEncode ([(3, 0)] : Edges)) = true := by
  decide +kernel
example : verify (bitEncode (path 1), bitEncode ([(2, 1)] : Edges)) = true := by
  decide +kernel
example : verify (bitEncode (path 0), bitEncode ([(2, 1)] : Edges)) = false := by
  decide +kernel

-- A newly added end edge can itself create an induced path.
example : verify (bitEncode ((4, [(0, 1), (1, 2)], 1) : CographEditingInstance),
    bitEncode ([(2, 3)] : Edges)) = false := by
  decide +kernel

-- Isolated vertices need not appear on either tape.
example : verify (bitEncode ((2 ^ 64, [], 0) : CographEditingInstance), []) = true := by
  decide +kernel

-- Reversed duplicates, a truncated input and a truncated certificate are rejected.
example : verify (bitEncode ((2, [(1, 0), (0, 1)], 2) : CographEditingInstance), []) = false := by
  decide
example : verify ([true], []) = false := by
  decide +kernel
example : verify (bitEncode ((0, [], 0) : CographEditingInstance), [true]) = false := by
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.CographEditingMemNP
