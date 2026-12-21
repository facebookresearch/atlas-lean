/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostHardness
import CSLibExt.Computability.Complexity.Karp.Clique

/-! # Tests for the reduction to sequencing with cumulative costs -/

namespace CSLibExtTest.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCost

open MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCost
open Cslib.Complexity.Karp

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec sequencingToMinimizeMaximumCumulativeCostDec :=
  satDec_polyManyOneRed_sequencingToMinimizeMaximumCumulativeCost

-- Undecodable SAT inputs go through the fixed negative CLIQUE instance.
example (s : List Bool) (h : Cslib.CookLevin.decodeCNF s = none) :
    convertGraph (reduceClique s) = [] := by
  rw [reduceClique, h]
  rfl

-- Even with no real vertices there is one purchase, followed by its zero-net refund.
example : target 0 0 [] = ([(0, 0), (1, 1)], [(0, 1), (0, 1)], 0, 0) := by decide

-- The pair order for three vertices is (0,2), (0,1), (1,2). Only (0,1) lacks an edge.
example : rows 3 [true, false, true] 0 = [(0, 16), (1, 16), (0, 16), (0, 16)] := by decide

-- At k = n, the purchase of the dummy vertex tests the entire graph.
example : bill 2 [true] (Finset.univ : Finset (V 2)) ({0, 1} ×ˢ {0, 1}) = budget 2 2 ∧
    bill 2 [false] (Finset.univ : Finset (V 2)) ({0, 1} ×ˢ {0, 1}) = budget 2 2 + 1 := by
  decide

end CSLibExtTest.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCost
