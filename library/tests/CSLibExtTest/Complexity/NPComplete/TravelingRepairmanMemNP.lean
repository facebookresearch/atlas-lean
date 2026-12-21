/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TravelingRepairmanMemNP

namespace MetaMathlibExt.Complexity.NPComplete.TravelingRepairman

open MetaMathlibExt.BitstringEncoding

example : travelingRepairmanDec ∈ Cslib.Complexity.NP := travelingRepairman_mem_NP

-- Route 1, 0, 2 reaches 0 at time 1 and 2 at time 4. The table is in location order.
private def input (k : ℕ) := bitEncode ((3, [[0, 1, 3], [1, 0, 2], [3, 2, 0]], 1, k) :
  TravelingRepairmanInstance)

private def witness := bitEncode (([1, 0, 2], [1, 0, 4]) : Certificate)

example : verify (input 5, witness) = true := by decide +kernel

-- The last arrival alone is not the latency.
example : verify (input 4, witness) = false := by decide +kernel

-- Understating the last arrival does not work, nor does repeating a location.
example : verify (input 4, bitEncode (([1, 0, 2], [1, 0, 3]) : Certificate)) = false := by
  decide +kernel
example : verify (input 5, bitEncode (([1, 0, 0], [1, 0, 0]) : Certificate)) = false := by
  decide +kernel

-- The first field uses the noncanonical payload [false] for 2. Distinct locations can have
-- distance zero in the stated metric conditions.
example : verify (delimit [false] ++ bitEncode (([[0, 0], [0, 0]], 0, 0) : List (List ℕ) × ℕ × ℕ),
    bitEncode (([0, 1], [0, 0]) : Certificate)) = true := by decide +kernel

-- The route and times work, but the unused direct distance violates the triangle inequality.
example : verify (bitEncode ((3, [[0, 1, 3], [1, 0, 5], [3, 5, 0]], 1, 5) :
    TravelingRepairmanInstance), witness) = false := by decide +kernel

-- A single location needs no leg. Malformed frames on either side are rejected.
example : verify (bitEncode ((1, [[0]], 0, 0) : TravelingRepairmanInstance),
    bitEncode (([0], [0]) : Certificate)) = true := by decide +kernel
example : verify ([true], witness) = false := by decide +kernel
example : verify (input 5, [true]) = false := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.TravelingRepairman
