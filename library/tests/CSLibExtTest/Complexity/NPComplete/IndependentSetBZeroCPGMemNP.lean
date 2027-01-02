/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IndependentSetBZeroCPGMemNP

/-!
# Tests of the B₀-CPG independent set verifier
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetBZeroCPG

open MetaMathlibExt.BitstringEncoding

example : independentSetBZeroCPGDec ∈ Cslib.Complexity.NP := independentSetBZeroCPG_mem_NP

-- Run the decoded check on the same framed pair as `mem_NP_of_polyRaw`, rejecting failed decodes.
private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (delimit q.1 ++ q.2)).elim false check

-- Empty certificate, although every one of the 1024 isolated vertices must be selected.
example : verify (bitEncode ((1024, [], 1024) : IndependentSetBZeroCPGInstance), []) = true := by
  decide

example : verify ([true], []) = false := by decide

-- A unit overlap has a common interior point only on the refined grid.
example : apart ((2, 0), (3, 0)) ((1, 0), (4, 0)) = false := by decide

-- Crossing in both interiors is forbidden, but a T-junction is a legal contact.
example : apart ((0, 1), (2, 1)) ((1, 0), (1, 2)) = false := by decide

private def junction : List Row := [((0, 0), (0, 1), (2, 1)), ((1, 1), (1, 0), (1, 1))]

example : verify (bitEncode ((2, [(0, 1)], 1) : IndependentSetBZeroCPGInstance),
    bitEncode junction) = true := by decide

-- The same two vertices cannot both be selected.
example : verify (bitEncode ((2, [(0, 1)], 2) : IndependentSetBZeroCPGInstance),
    bitEncode junction) = false := by decide

-- Adjacent vertices cannot both use the sole slot outside the independent set.
example : verify (bitEncode ((2, [(0, 1)], 1) : IndependentSetBZeroCPGInstance),
    bitEncode ([((0, 1), (0, 1), (2, 1)), ((1, 1), (1, 0), (1, 1))] : List Row)) = false := by
  decide

-- The verifier also checks for spurious contacts, not just for missing ones.
example : verify (bitEncode ((2, [], 1) : IndependentSetBZeroCPGInstance),
    bitEncode junction) = false := by decide

-- Missing endpoints and a reversed duplicate edge must be rejected.
example : verify (bitEncode ((2, [(0, 1)], 1) : IndependentSetBZeroCPGInstance), []) = false := by
  decide

example : verify (bitEncode ((2, [(0, 1), (1, 0)], 1) : IndependentSetBZeroCPGInstance),
    bitEncode junction) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.IndependentSetBZeroCPG
