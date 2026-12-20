/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectorsMemNP

namespace MetaMathlibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectors

open MetaMathlibExt.BitstringEncoding

example : expectedRetrievalCostFixedSectorsDec 2 ∈ Cslib.Complexity.NP :=
  expectedRetrievalCostFixedSectors_mem_NP 2 le_rfl

-- Two different encodings of a half give equality at the rational bound.
example : verify (m := 2) (by decide)
    (bitEncode (([(1, 2), (2, 4)], (1, 2)) : ExpectedRetrievalCostFixedSectorsInstance),
      bitEncode ([0, 1] : List ℕ)) = true := by
  rw [verify_iff _ (bitDecode_bitEncode _)]
  unfold WellFormed Function.Surjective
  decide +kernel

-- The same assignment fails below the threshold.
example : verify (m := 2) (by decide)
    (bitEncode (([(1, 2), (2, 4)], (1, 3)) : ExpectedRetrievalCostFixedSectorsInstance),
      bitEncode ([0, 1] : List ℕ)) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff _ (bitDecode_bitEncode _)]
  unfold WellFormed Function.Surjective
  decide +kernel

-- A record with mass zero still occupies a sector.
example : verify (m := 2) (by decide)
    (bitEncode (([(1, 1), (0, 3)], (1, 1)) : ExpectedRetrievalCostFixedSectorsInstance),
      bitEncode ([0, 1] : List ℕ)) = true := by
  rw [verify_iff _ (bitDecode_bitEncode _)]
  unfold WellFormed Function.Surjective
  decide +kernel

-- An out-of-range label defaults to zero, leaving the second sector empty.
example : verify (m := 2) (by decide)
    (bitEncode (([(1, 1), (0, 3)], (1, 1)) : ExpectedRetrievalCostFixedSectorsInstance),
      bitEncode ([0, 2] : List ℕ)) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff _ (bitDecode_bitEncode _)]
  unfold WellFormed Function.Surjective
  decide +kernel

-- Zero denominators and truncated inputs are rejected.
example : verify (m := 2) (by decide)
    (bitEncode (([(1, 1), (0, 0)], (1, 1)) : ExpectedRetrievalCostFixedSectorsInstance),
      bitEncode ([0, 1] : List ℕ)) = false := by decide +kernel

example : verify (m := 2) (by decide) ([true], []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectors
