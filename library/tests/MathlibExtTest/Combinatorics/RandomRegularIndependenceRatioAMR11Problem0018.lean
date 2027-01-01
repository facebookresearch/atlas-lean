/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RandomRegularIndependenceRatioAMR11Problem0018
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.IntervalCases

/-! # Tests for `MathlibExt.Combinatorics.RandomRegularIndependenceRatioAMR11Problem0018` -/

namespace MathlibExtTest.RandomRegularIndependenceRatioAMR11Problem0018

open MathlibExt.Combinatorics.RandomRegularIndependenceRatioAMR11Problem0018Wanted
open Filter Topology

-- Test section: regular graphs. The complete graph on `d + 1` vertices is `d`-regular.
example (d : ℕ) : (⊤ : SimpleGraph (Fin (d + 1))) ∈ regularGraphs (d + 1) d := by
  classical
  simp only [regularGraphs, Finset.mem_filter, Finset.mem_univ, true_and]
  intro v
  convert SimpleGraph.complete_graph_degree v
  simp

-- There is no `1`-regular graph on three vertices, since `3 * 1` is odd.
private theorem regularGraphs_three_one : regularGraphs 3 1 = ∅ := by
  classical
  refine Finset.filter_eq_empty_iff.2 fun G _ hG ↦ ?_
  have h := G.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl fun v _ ↦ (by convert hG v : G.degree v = 1)] at h
  simp at h
  omega

-- Where no regular graph exists the deviation probability is `0`.
example (c ε : ℝ) : ratioDeviationProb 3 1 c ε = 0 := by
  simp [ratioDeviationProb, regularGraphs_three_one]

-- Test section: the single edge is the only `1`-regular graph on two vertices.
private theorem regularGraphs_two_one : regularGraphs 2 1 = {⊤} := by
  classical
  ext G
  simp only [regularGraphs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hG
    have h0 : G.degree 0 = 1 := by convert hG 0
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj 0).1 (by omega)
    have hw1 : w = 1 := by
      have := hw.ne
      omega
    subst hw1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [hw, hw.symm]
  · rintro rfl v
    convert SimpleGraph.complete_graph_degree v
    simp

-- Its independence number is `1`, so the ratio is `1 / 2`.
private theorem indepNum_top_two : (⊤ : SimpleGraph (Fin 2)).indepNum = 1 := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (⊤ : SimpleGraph (Fin 2)).exists_isNIndepSet_indepNum
    rw [← hS.card_eq, Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    exact hS.isIndepSet ha hb hab hab
  · have h : (⊤ : SimpleGraph (Fin 2)).IsIndepSet (({0} : Finset (Fin 2)) : Set (Fin 2)) := by
      simp
    simpa using h.card_le_indepNum

-- The ratio never deviates from `1 / 2`, and it always deviates from `0` by more than `1 / 4`.
example (ε : ℝ) (hε : 0 < ε) : ratioDeviationProb 2 1 (1 / 2) ε = 0 := by
  simp [ratioDeviationProb, regularGraphs_two_one, Finset.filter_singleton, indepNum_top_two,
    hε.le]

example : ratioDeviationProb 2 1 0 (1 / 4) = 1 := by
  have h : (1 / 4 : ℝ) < |((1 : ℕ) : ℝ) / (2 : ℕ) - 0| := by
    rw [abs_of_nonneg] <;> norm_num
  simp only [ratioDeviationProb, regularGraphs_two_one, Finset.filter_singleton,
    indepNum_top_two, ite_eq_left h]
  simp

-- Test section: the theorem for random cubic graphs.
example : ∃ c : ℝ, ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n ↦ ratioDeviationProb n 3 c ε) atTop (𝓝 0) :=
  independenceRatioConverges_holds 3 (by norm_num)

end MathlibExtTest.RandomRegularIndependenceRatioAMR11Problem0018
