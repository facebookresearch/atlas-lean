/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.HardyLittlewoodMaximalReal
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set
open MathlibExt.MeasureTheory.HardyLittlewoodMaximalReal

-- Apply the finite covering lemma to four open intervals overlapping in a chain.
-- See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, Example 4.5
-- (not read; unverified).
example : ∃ u : Finset (Fin 4),
    (u : Set (Fin 4)).PairwiseDisjoint
      (fun i => Ioo (![0, 9, 14, 21] i : ℝ) (![10, 15, 22, 31] i)) ∧
    ⋃ i, Ioo (![0, 9, 14, 21] i : ℝ) (![10, 15, 22, 31] i) ⊆
      ⋃ k ∈ u, Ioo (2 * (![0, 9, 14, 21] k : ℝ) - ![10, 15, 22, 31] k)
        (2 * ![10, 15, 22, 31] k - ![0, 9, 14, 21] k) :=
  exists_pairwiseDisjoint_Ioo_subset_iUnion_Ioo _ _ (by intro i; fin_cases i <;> norm_num)

-- The maximal function of the zero function vanishes.
example (b : ℝ) : hlMaximal 0 b = 0 := by
  simp [hlMaximal]

-- The maximal inequality for the indicator function of `[0, 1]` at height `1 / 4`.
example : volume {b | ENNReal.ofReal (1 / 4) < hlMaximal ((Icc (0 : ℝ) 1).indicator 1) b} ≤
    ENNReal.ofReal 12 := by
  have hint : Integrable ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  refine (volume_setOf_lt_hlMaximal_le hint (by norm_num : (0 : ℝ) < 1 / 4)).trans_eq ?_
  have habs : (fun y => |(Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) y|) =
      (Icc (0 : ℝ) 1).indicator 1 := by
    ext y
    by_cases hy : y ∈ Icc (0 : ℝ) 1 <;> simp [hy]
  rw [habs, integral_indicator_one measurableSet_Icc]
  norm_num
