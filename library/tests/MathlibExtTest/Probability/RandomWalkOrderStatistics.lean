/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomWalkOrderStatistics
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Ranked positions of short walks, including ties and the starting point -/

namespace MathlibExtTest.Probability.RandomWalkOrderStatistics

open MathlibExt.Probability.RandomWalkTailMeasurability (randomWalkPartialSum)
open WantedExt.Probability.RandomWalkOrderStatistics

-- Increments 2, 0, -3 give positions 0, 2, 2, -1. Both visits to 2 must survive sorting.
private def increments : ℕ → Unit → ℝ
  | 0, _ => 2
  | 1, _ => 0
  | _, _ => -3

example : let data := (randomWalkOrderStatisticsAndGaps increments 3 (by decide) ()).val
    data.1 = ![2, 2, 0, -1] ∧ data.2 = ![0, 2, 1] := by
  let result := randomWalkOrderStatisticsAndGaps increments 3 (by decide) ()
  obtain ⟨_, perm, ordered, _, gaps⟩ := result.property
  have values : List.ofFn (fun j : Fin 4 ↦ randomWalkPartialSum increments j ()) =
      [0, 2, 2, -1] := by
    norm_num [List.ofFn_succ, randomWalkPartialSum, Finset.sum_range_succ, increments]
  conv_rhs at perm => rw [values]
  have reorder : ([0, 2, 2, -1] : List ℝ).Perm [2, 2, 0, -1] :=
    (List.Perm.swap 2 0 [2, -1]).trans ((List.Perm.swap 2 0 [-1]).cons 2)
  have sorted : ([2, 2, 0, -1] : List ℝ).SortedGE := by
    norm_num [List.sortedGE_iff_pairwise, List.pairwise_cons]
  have ranks : result.val.1 = ![2, 2, 0, -1] := by
    apply List.ofFn_injective
    exact (perm.trans reorder).eq_of_sortedGE ordered.sortedGE_ofFn sorted
  refine ⟨ranks, ?_⟩
  change result.val.2 = _
  funext k
  rw [(gaps k).1, ranks]
  fin_cases k <;> norm_num

-- A single downward step has the starting point as its maximum, including the tie at d = 0.
example (d : ℝ) (hd : 0 ≤ d) :
    let data := (randomWalkOrderStatisticsAndGaps (fun _ (_ : Unit) ↦ -d) 1 (by decide) ()).val
    data.1 = ![0, -d] ∧ data.2 0 = d := by
  let result := randomWalkOrderStatisticsAndGaps (fun _ (_ : Unit) ↦ -d) 1 (by decide) ()
  obtain ⟨_, perm, ordered, _, gaps⟩ := result.property
  have values : List.ofFn (fun j : Fin 2 ↦ randomWalkPartialSum (fun _ (_ : Unit) ↦ -d) j ()) =
      [0, -d] := by simp [List.ofFn_succ, randomWalkPartialSum]
  conv_rhs at perm => rw [values]
  have sorted : ([0, -d] : List ℝ).SortedGE := by
    simp [List.sortedGE_iff_pairwise, List.pairwise_cons, hd]
  have ranks : result.val.1 = ![0, -d] := by
    apply List.ofFn_injective
    exact perm.eq_of_sortedGE ordered.sortedGE_ofFn sorted
  refine ⟨ranks, ?_⟩
  change result.val.2 0 = _
  rw [(gaps 0).1, ranks]
  simp

end MathlibExtTest.Probability.RandomWalkOrderStatistics
