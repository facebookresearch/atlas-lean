/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinBisectionUnitDiskGraphsMemNP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for MINIMUM BISECTION on unit disk graphs
-/

namespace CSLibExtTest.Complexity.NPComplete.MinBisectionUnitDiskGraphsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open PlanarKMeans (RatCode point)
open MaxCutUnitDiskGraphs (MaxCutUnitDiskGraphsInstance)
open MinBisectionUnitDiskGraphs

example : minBisectionUnitDiskGraphsDec ∈ Cslib.Complexity.NP :=
  minBisectionUnitDiskGraphs_mem_NP

private def center (x : ℕ) : RatCode × RatCode := (((x, 0), 1), ((0, 0), 1))

-- A path of odd order. Both edges have length exactly one, and isolating a leaf cuts one edge.
example : minBisectionUnitDiskGraphsDec (bitEncode
    (([center 0, center 1, center 2], [(0, 1), (1, 2)], 1) : MaxCutUnitDiskGraphsInstance)) =
    true := by
  simp only [minBisectionUnitDiskGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by decide, ?_, by unfold MaxCut.WellFormed; decide, ?_, by decide⟩,
    {0}, by decide, by decide, ?_⟩
  · norm_num [center, RatCode.val]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Cslib.Complexity.Karp.edgeGraph, UnitDiskDominatingSet.unitDiskGraph,
        SimpleGraph.fromRel_adj, EuclideanSpace.dist_eq, Real.sqrt_le_left, Fin.sum_univ_two,
        point, center, RatCode.val, Real.dist_eq]
  · rintro ⟨cut, hs, hl, hc⟩
    obtain rfl := hs.eq_of_length hl
    exact absurd (hc (1, 2) (by decide)) (by decide)

-- Distinct rational codes can represent the same center.
example : minBisectionUnitDiskGraphsDec (bitEncode
    (([center 1, (((2, 0), 2), ((0, 0), 1))], [(0, 1)], 1) : MaxCutUnitDiskGraphsInstance)) =
    false := by
  norm_num [minBisectionUnitDiskGraphsDec, MaxCutUnitDiskGraphs.WellFormed, center, RatCode.val]

-- Even an empty edge list does not waive positivity of the bound.
example : minBisectionUnitDiskGraphsDec (bitEncode
    (([center 0], [], 0) : MaxCutUnitDiskGraphsInstance)) = false := by
  simp [minBisectionUnitDiskGraphsDec, MaxCutUnitDiskGraphs.WellFormed]

example : minBisectionUnitDiskGraphsDec [true] = false := by
  have h : bitDecode (α := MaxCutUnitDiskGraphsInstance) [true] = none := by decide
  simp [minBisectionUnitDiskGraphsDec, h]

end CSLibExtTest.Complexity.NPComplete.MinBisectionUnitDiskGraphsMemNP
