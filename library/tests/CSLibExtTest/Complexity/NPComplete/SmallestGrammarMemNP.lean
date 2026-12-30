/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SmallestGrammarMemNP

/-! # Tests for the SMALLEST GRAMMAR verifier -/

namespace CSLibExtTest.Complexity.NPComplete.SmallestGrammarMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SmallestGrammar

-- A two-letter definition and three references spell six letters at cost five.
private def shared : Table := [[[0, 1], [0, 1], [0, 1]], [[0], [1]]]

example : verify (bitEncode (([0, 1, 0, 1, 0, 1], 5) : SmallestGrammarInstance),
    bitEncode shared) = true := by
  simp only [verify, bitDecode_bitEncode, Option.elim_some]
  decide

example : check (([0, 1, 0, 1, 0, 1], 4), shared) = false := by decide

-- A circular explanation and a missing referenced word both fail.
example : check (([1, 2], 1), [[[1, 2]]]) = false := by decide
example : check (([1, 2, 3], 2), [[[1, 2], [3]]]) = false := by decide

-- The empty word requires an empty row; it is not supplied by an empty table.
example : check (([], 0), [[]]) = true := by decide
example : check (([], 0), []) = false := by decide
example : check (([1], 2), [[[], [1]], []]) = true := by decide

/-- The verifier matches the noncanonical spelling of 2 from
`CSLibExtTest.Complexity.NPComplete.AdditionChainSequenceMemNP` with a canonical certificate. -/
example : verify (delimit (delimit [false]) ++ [true], bitEncode ([[[2]]] : Table)) = true := by
  have h : bitDecode (α := SmallestGrammarInstance) (delimit (delimit [false]) ++ [true]) =
      some ([2], 1) := rfl
  simp only [verify, h, bitDecode_bitEncode, Option.elim_some]
  decide

example : verify (bitEncode (([], 0) : SmallestGrammarInstance), [true]) = false := by
  have h : bitDecode (α := Table) [true] = none := rfl
  simp [verify, h]

example : smallestGrammarDec ∈ Cslib.Complexity.NP := smallestGrammar_mem_NP

end CSLibExtTest.Complexity.NPComplete.SmallestGrammarMemNP
