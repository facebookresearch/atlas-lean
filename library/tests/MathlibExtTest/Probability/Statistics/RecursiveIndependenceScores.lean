/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.RecursiveIndependenceScores
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Nonempty seed sets in recursive score assignment -/

namespace MathlibExtTest.Probability.RecursiveIndependence.Scores

open MathlibExt.Probability.RecursiveIndependence
open MathlibExt.Probability.Statistics.MultipleTesting

private theorem filter₂ (p : Fin 2 → Prop) [DecidablePred p] :
    Finset.univ.filter p = if p 0 then (if p 1 then {0, 1} else {0})
      else (if p 1 then {1} else ∅) := by
  by_cases a : p 0 <;> by_cases b : p 1 <;> ext k <;> fin_cases k <;> simp [a, b]

private theorem seed₂ (x : Fin 2 → ℝ) (i : Fin 2) :
    bhSeedScore x i = min 1 (if x i ≤ x 0 then
      if x i ≤ x 1 then min (rankAdjusted Finset.univ x 0) (rankAdjusted Finset.univ x 1)
      else rankAdjusted Finset.univ x 0 else rankAdjusted Finset.univ x 1) := by
  unfold bhSeedScore
  by_cases a : x i ≤ x 0 <;> by_cases b : x i ≤ x 1 <;>
    fin_cases i <;> simp_all [filter₂] <;> split_ifs <;> simp_all

private noncomputable def first : Fin 2 → ℝ := ![1 / 100, 1]
private noncomputable def both : Fin 2 → ℝ := ![3 / 100, 4 / 100]

private theorem seedFirst : bhSeedScore first = ![2 / 100, 1] := by
  funext i; rw [seed₂]; fin_cases i <;>
    norm_num [rankAdjusted, first, filter₂]

private theorem seedBoth : bhSeedScore both = ![4 / 100, 4 / 100] := by
  funext i; rw [seed₂]; fin_cases i <;>
    norm_num [rankAdjusted, both, filter₂]

private theorem rankBoth : rankAdjusted Finset.univ both = ![6 / 100, 4 / 100] := by
  funext i; fin_cases i <;>
    norm_num [rankAdjusted, both, filter₂]

private theorem bh_first : bhRejections (1 / 20) first = {0} := by
  have hb := bhIndex_le (1 / 20) first
  have h₁ : 1 ≤ bhIndex (1 / 20) first := le_bhIndex (by decide) (by
    norm_num [numBelow, first, filter₂])
  have h₂ : bhIndex (1 / 20) first ≠ 2 := by
    intro h
    have hc := bhIndex_le_numBelow (1 / 20) first
    rw [h] at hc
    norm_num [numBelow, first, filter₂] at hc
  have hk : bhIndex (1 / 20) first = 1 := by omega
  ext i; simp only [bhRejections, Finset.mem_filter, hk]; fin_cases i <;> norm_num [first]

private theorem bh_both : bhRejections (1 / 20) both = Finset.univ := by
  have hk : bhIndex (1 / 20) both = 2 := le_antisymm (bhIndex_le ..) (le_bhIndex (by decide) (by
    norm_num [numBelow, both, filter₂]))
  ext i; simp only [bhRejections, Finset.mem_filter, hk]; fin_cases i <;> norm_num [both]

-- The adjusted seed score, not the smaller raw value or the smaller edge score, propagates.
example : assignedScores (1 / 20) first (fun _ _ => 1 / 100) = ![2 / 100, 2 / 100] := by
  simp only [assignedScores, bh_first, seedFirst,
    (show (Finset.univ : Finset (Fin 2)) \ {0} = {1} by decide)]
  funext j; fin_cases j <;>
    norm_num [extendScores, routeScore, rankAdjusted, Finset.filter_singleton]

-- With raw scores 0.03 and 0.04 the BH seed keeps both, but only the second passes the
-- individual rank threshold. A high edge score cannot recover the other candidate.
example : assignedScores (1 / 20) both (fun _ _ => 1) = ![4 / 100, 4 / 100] ∧
    supplementScores (1 / 20) both (fun _ _ => 1) = ![1, 4 / 100] := by
  constructor
  · simp only [assignedScores, bh_both, seedBoth]
    simp [extendScores]
  · have seed : Finset.univ.filter (fun j => (![6 / 100, 4 / 100] : Fin 2 → ℝ) j ≤ 1 / 20) =
        {1} := by ext j; simp only [Finset.mem_filter]; fin_cases j <;> norm_num
    simp only [supplementScores, rankBoth, seed,
      (show (Finset.univ : Finset (Fin 2)) \ {1} = {0} by decide)]
    funext j; fin_cases j <;>
      norm_num [extendScores, routeScore, rankAdjusted, Finset.filter_singleton]

private noncomputable def chainScores : Fin 3 → ℝ := ![1 / 100, 1, 1]

-- Only 0 seeds the search. The edge 0--1 determines the next frontier, and only the
-- edge 1--2 opens the last candidate; stopping after one round would leave 2 unreached.
-- The first pass over two candidates doubles 1/50 to 1/25, then the next round must carry
-- that 1/25 along instead of starting from the raw edge score again.
private noncomputable def links (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / 50
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 / 100 else 1

example : extendScores (1 / 20) links 3 {0} {1, 2} chainScores = ![1 / 100, 1 / 25, 1 / 25] := by
  let raw : Fin 3 → ℝ := ![1, 1 / 50, 1]
  let ranked : Fin 3 → ℝ := ![1, 1 / 25, 1]
  have r : (fun j => routeScore {0} (by simp) chainScores (fun i => links i j)) = raw := by
    funext j; fin_cases j <;> norm_num [raw, routeScore, chainScores, links]
  have p : rankAdjusted {1, 2} raw = ranked := by
    funext j; fin_cases j <;>
      norm_num [raw, ranked, rankAdjusted, Finset.filter_insert, Finset.filter_singleton]
  have f : ({1, 2} : Finset (Fin 3)).filter (fun j => ranked j ≤ 1 / 20) = {1} := by
    ext j; simp only [Finset.mem_filter]; fin_cases j <;> norm_num [ranked]
  have st : (fun j => if j ∈ ({1, 2} : Finset (Fin 3)) then ranked j else chainScores j) =
      ![1 / 100, 1 / 25, 1] := by funext j; fin_cases j <;> norm_num [ranked, chainScores]
  rw [extendScores]
  simp only [dite_eq_left (show ({0} : Finset (Fin 3)).Nonempty by decide), r, p, f, st,
    (show ({1, 2} : Finset (Fin 3)) \ {1} = {2} by decide)]
  funext j; fin_cases j <;> norm_num [extendScores, links, routeScore, rankAdjusted,
    Finset.filter_singleton]

end MathlibExtTest.Probability.RecursiveIndependence.Scores
