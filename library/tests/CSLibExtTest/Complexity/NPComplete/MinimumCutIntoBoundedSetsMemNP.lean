/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MinimumCutIntoBoundedSetsMemNP

/-!
# Tests for MINIMUM CUT INTO BOUNDED SETS membership
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumCutIntoBoundedSetsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumCutIntoBoundedSets

example : minimumCutIntoBoundedSetsDec ∈ Cslib.Complexity.NP := minimumCutIntoBoundedSets_mem_NP

-- Only three vertices need labels. The internal edge costs nothing and the two crossing edges
-- cost 5 + 7, leaving one unit of slack. The two sides have exactly enough room in total.
private abbrev sparse : MinimumCutIntoBoundedSetsInstance :=
  (2 ^ 40, [(0, 1, 5), (2, 0, 100), (1, 2, 7)], 0, 1, 2 ^ 39, 13)

example : verify (bitEncode sparse, certificate sparse.2.1 [0, 2] [1] 1) = true := by
  rw [certificate_iff (bitDecode_bitEncode _)]
  unfold Fits WellFormed
  decide

-- Omitting an endpoint or counting the wrong slack must fail.
example : verify (bitEncode sparse, certificate sparse.2.1 [0] [1] 0) ≠ true := by
  rw [Ne, certificate_iff (bitDecode_bitEncode _)]
  unfold Fits WellFormed
  decide

example : verify (bitEncode sparse, certificate sparse.2.1 [0, 2] [1] 0) ≠ true := by
  rw [Ne, certificate_iff (bitDecode_bitEncode _)]
  unfold Fits WellFormed
  decide

-- All listed vertices fit, but the remaining isolated vertices cannot be placed.
private abbrev crowded : MinimumCutIntoBoundedSetsInstance := (5, [], 0, 1, 2, 1)

example : verify (bitEncode crowded, certificate [] [0] [1] 1) ≠ true := by
  rw [Ne, certificate_iff (bitDecode_bitEncode crowded)]
  unfold Fits WellFormed
  decide

-- Two entries with the same ordered endpoints but distinct weights are not two edges.
private abbrev repeated : MinimumCutIntoBoundedSetsInstance := (2, [(0, 1, 2), (0, 1, 3)], 0, 1, 1, 5)

example : verify (bitEncode repeated, certificate repeated.2.1 [0] [1] 0) ≠ true := by
  rw [Ne, certificate_iff (bitDecode_bitEncode _)]
  unfold Fits WellFormed
  decide

-- The vertex 2 can be written as [false] or [false, true]; both yield the same key.
example : keyRaw [] (delimit [false] ++ (delimit [] ++ [true])) =
    keyRaw [] (delimit [false, true] ++ (delimit [] ++ [true])) := by decide

example (w : List Bool) : verify ([true], w) = false := by
  have hx : bitDecode (α := MinimumCutIntoBoundedSetsInstance) [true] = none := rfl
  simp [verify, hx]

end CSLibExtTest.Complexity.NPComplete.MinimumCutIntoBoundedSetsMemNP
