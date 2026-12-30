/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.ShellabilityMemNP

/-! # Tests for the SHELLABILITY verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.Shellability

open MetaMathlibExt.BitstringEncoding

example : shellabilityDec 2 ∈ Cslib.Complexity.NP := shellability_mem_NP 2 le_rfl

private def accepts (i s : ShellabilityInstance) := verify 2 (bitEncode i, bitEncode s)

-- Repeated or permuted input rows represent a single facet, listed only once in the order.
example : accepts [[0, 1, 2], [2, 1, 0]] [[1, 2, 0]] = true := by decide
example : accepts [[0, 1, 2]] [[0, 1, 2], [1, 2, 0]] = false := by decide

-- The middle triangle joins the other two along edges. They meet only in a vertex.
private def strip : ShellabilityInstance := [[0, 1, 2], [1, 2, 3], [2, 3, 4]]

example : accepts strip strip = true := by decide
example : accepts strip [[0, 1, 2], [2, 3, 4], [1, 2, 3]] = false := by decide
example : accepts strip [[0, 1, 2], [1, 2, 3]] = false := by decide
example : accepts [[0, 1, 2]] [[0, 1, 2], [1, 2, 3]] = false := by decide

-- An edge and a separate vertex give an impure intersection despite the correct top size.
example : orderedTest (bitEncode (strip ++ [[0, 1, 4]])) = false := by decide +kernel

-- Malformed inputs and broken framing.
example : accepts [] [] = false := by decide
example : accepts [[0, 1, 1]] [[0, 1, 1]] = false := by decide
example : accepts [[0, 1]] [[0, 1]] = false := by decide
example : accepts [[0, 1, 2], [0, 1]] [[0, 1, 2]] = false := by decide
example : verify 2 ([true], []) = false := by decide
example : verify 2 (bitEncode strip, [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.Shellability
