/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathwidthBagCertificates

/-!
# Sparse path-decomposition certificate tests

The stamps need not be consecutive or listed in order, but the bags containing a vertex must
be consecutive in stamp order, every edge must lie in a bag, and every bag must fit the bound.
-/

namespace CSLibExtTest.Complexity.NPComplete.PathwidthBagCertificates

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PathwidthBagCertificates
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs (PathwidthChordalGraphsFeasible)

example : bagsOK [(0, 1), (1, 2)] 1 [(9, [1, 2]), (3, [0, 1])] = true := by decide

-- A passing list of bags gives a decomposition for any vertex count, here with isolated vertices.
example : PathwidthChordalGraphsFeasible (2 ^ 60, [(0, 1), (1, 2)], 1) :=
  feasible_of_bagsOK (R := [(9, [1, 2]), (3, [0, 1])]) (by decide)

example : bagsOK [(0, 1)] 1 [(0, [0]), (1, [1])] = false := by decide

example : bagsOK [(0, 1)] 1 [(0, [0, 1, 2])] = false := by decide

example : bagsOK [] 1 [(1, [0]), (1, [])] = false := by decide

example : bagsOK [] 1 [(3, [1]), (1, [1]), (2, [0])] = false := by decide

-- The raw checker must reject nonconsecutive occurrences even for an empty edge list.
example : readBags (bitEncode ([] : List (ℕ × ℕ))) (bitEncode (1 : ℕ))
    (bitEncode ([(3, [1]), (1, [1]), (2, [])] : List (ℕ × List ℕ))) = false := by
  rw [readBags_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

end CSLibExtTest.Complexity.NPComplete.PathwidthBagCertificates
