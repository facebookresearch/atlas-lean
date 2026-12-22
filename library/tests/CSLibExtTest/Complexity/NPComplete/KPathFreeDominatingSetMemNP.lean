/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.KPathFreeDominatingSetMemNP

namespace MetaMathlibExt.Complexity.NPComplete.KPathFreeDominatingSet

open MetaMathlibExt.BitstringEncoding (bitEncode delimit)
open Kernel (KernelInstance)

example : kPathFreeDominatingSetDec 2 ∈ Cslib.Complexity.NP :=
  kPathFreeDominatingSet_mem_NP 2 le_rfl

-- Only the target may be left out. Neither the certificate nor the search lists the isolates.
private def sparse := bitEncode ((1000000, [(0, 1)]) : KernelInstance)

example : verify 2 (sparse, bitEncode ([1] : List ℕ)) = true := by decide +kernel
example : verify 2 (sparse, bitEncode ([0] : List ℕ)) = false := by decide +kernel
example : verify 2 (sparse, []) = false := by decide +kernel
example : verify 3 (sparse, []) = true := by decide +kernel

-- A walk around a two-cycle repeats a vertex, so it cannot witness a three-vertex path.
example : forbidden 3 (bitEncode ([(0, 1), (1, 0)] : List (ℕ × ℕ))) [] = false := by
  decide +kernel

example : forbidden 3 (bitEncode ([(0, 1), (1, 2)] : List (ℕ × ℕ))) [] = true := by
  decide +kernel

-- The two payloads for 2 have the same value; the arc must count as repeated.
example : valid (delimit (bitEncode (3 : ℕ)) ++ delimit (delimit [] ++ [false]) ++
    delimit (delimit [] ++ [false, true])) = false := by decide +kernel

example : verify 2 ([], []) = false := by decide +kernel
example : verify 2 (sparse, [true]) = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.KPathFreeDominatingSet
