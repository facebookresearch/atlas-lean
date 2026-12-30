/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CliqueUnitTwoIntervalMemNP

/-! # CLIQUE on unit 2-interval graphs certificate tests -/

open MetaMathlibExt.Complexity.NPComplete.CliqueUnitTwoInterval
open MetaMathlibExt.BitstringEncoding

example : cliqueUnitTwoIntervalDec ∈ Cslib.Complexity.NP :=
  cliqueUnitTwoInterval_mem_NP

-- The path `0 - 1 - 2` with unit intervals (scale `D = 1`) and the clique `{0, 1}`.
example : check 3 2 [(0, 1), (1, 2)] [(0, 1), (1, 0)] [0, 1] 1
    [(0, (0, 1), (10, 11)), (1, (1, 2), (20, 21)), (2, (2, 3), (30, 31))] = true := by decide

-- The same certificate on bit strings.
set_option maxRecDepth 8000 in
example : verify (bitEncode ((3, [(0, 1), (1, 2)], 2) : CliqueUnitTwoIntervalInstance),
    bitEncode (([(0, 1), (1, 0)], [0, 1], 1,
      [(0, (0, 1), (10, 11)), (1, (1, 2), (20, 21)), (2, (2, 3), (30, 31))]) : Cert)) =
        true := by decide

-- `0` and `2` are not adjacent.
example : check 3 2 [(0, 1), (1, 2)] [(0, 1), (1, 0)] [0, 2] 1
    [(0, (0, 1), (10, 11)), (1, (1, 2), (20, 21)), (2, (2, 3), (30, 31))] = false := by decide

-- Repeating a vertex does not make a larger clique.
example : check 3 2 [(0, 1), (1, 2)] [(0, 1), (1, 0)] [1, 1] 1
    [(0, (0, 1), (10, 11)), (1, (1, 2), (20, 21)), (2, (2, 3), (30, 31))] = false := by decide

-- A clique vertex must be a vertex of the graph.
example : check 3 1 [(0, 1), (1, 2)] [(0, 1), (1, 0)] [3] 1
    [(0, (0, 1), (10, 11)), (1, (1, 2), (20, 21)), (2, (2, 3), (30, 31))] = false := by decide

-- An interval of length other than the scale is rejected.
example : check 3 2 [(0, 1), (1, 2)] [(0, 1), (1, 0)] [0, 1] 1
    [(0, (0, 2), (10, 11)), (1, (1, 2), (20, 21)), (2, (2, 3), (30, 31))] = false := by decide

-- The two intervals of a vertex must be disjoint.
example : check 3 2 [(0, 1), (1, 2)] [(0, 1), (1, 0)] [0, 1] 1
    [(0, (0, 1), (1, 2)), (1, (1, 2), (20, 21)), (2, (2, 3), (30, 31))] = false := by decide

-- The scale must be positive.
example : check 2 1 [(0, 1)] [(0, 1)] [0] 0 [(0, (0, 0), (5, 5)), (1, (0, 0), (9, 9))] =
    false := by decide

-- `K = 0` and `K > n` are malformed.
example : check 2 0 [(0, 1)] [(0, 1)] [] 1 [(0, (0, 1), (5, 6)), (1, (1, 2), (9, 10))] =
    false := by decide

example : check 2 3 [(0, 1)] [(0, 1)] [0, 1] 1 [(0, (0, 1), (5, 6)), (1, (1, 2), (9, 10))] =
    false := by decide

-- A bit string that is no certificate is rejected.
example : verify (bitEncode ((2, [(0, 1)], 1) : CliqueUnitTwoIntervalInstance), [true]) =
    false := by decide

example : cliqueUnitTwoIntervalDec [] = false := by
  have h : bitDecode (α := CliqueUnitTwoIntervalInstance) [] = none := rfl
  simp [cliqueUnitTwoIntervalDec_def, h]
