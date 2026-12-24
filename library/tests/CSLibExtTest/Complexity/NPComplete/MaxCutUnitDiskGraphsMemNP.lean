/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaxCutUnitDiskGraphsMemNP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for MAX CUT on unit disk graphs
-/

namespace CSLibExtTest.Complexity.NPComplete.MaxCutUnitDiskGraphsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MaxCutUnitDiskGraphs PlanarKMeans

example : maxCutUnitDiskGraphsDec ∈ Cslib.Complexity.NP := maxCutUnitDiskGraphs_mem_NP

-- A three-leaf star: each leaf is exactly one unit from the center.
private def star (k : ℕ) : MaxCutUnitDiskGraphsInstance :=
  let z : RatCode := ((0, 0), 1)
  let u : RatCode := ((1, 0), 1)
  ([(z, z), (u, z), (((0, 1), 1), z), (z, u)], [(0, 1), (0, 2), (0, 3)], k)

-- The cut isolating the center need not be a bisection.
example : maxCutUnitDiskGraphsDec (bitEncode (star 3)) = true := by
  simp only [maxCutUnitDiskGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by decide, ?_, ?_, ?_, by decide⟩,
    {0}, by decide, (star 3).2.1, List.Sublist.refl _, le_rfl, by decide⟩
  · norm_num [star, RatCode.val]
  · unfold MaxCut.WellFormed
    decide
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [star, Cslib.Complexity.Karp.edgeGraph, UnitDiskDominatingSet.unitDiskGraph,
        SimpleGraph.fromRel_adj, point, RatCode.val, EuclideanSpace.dist_eq, Fin.sum_univ_two,
        Real.dist_eq, Real.sqrt_le_left, sq_abs]

example : maxCutUnitDiskGraphsDec (bitEncode (star 4)) = false := by
  rw [Bool.eq_false_iff, ne_eq]
  simp only [maxCutUnitDiskGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  rintro ⟨_, _, _, cut, hsub, hlen, _⟩
  exact Nat.not_le_of_gt (show (star 4).2.1.length < (star 4).2.2 by decide)
    (hlen.trans hsub.length_le)

example : maxCutUnitDiskGraphsDec (bitEncode (star 0)) = false := by
  simp [maxCutUnitDiskGraphsDec, WellFormed, star]

example : maxCutUnitDiskGraphsDec [true] = false := by
  have h : bitDecode (α := MaxCutUnitDiskGraphsInstance) [true] = none := by decide
  simp [maxCutUnitDiskGraphsDec, h]

end CSLibExtTest.Complexity.NPComplete.MaxCutUnitDiskGraphsMemNP
