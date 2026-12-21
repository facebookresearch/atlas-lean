/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranOpxDGraphStackIsTheta

/-!
# Tests for stacked increasing graphs
-/

open MetaMathlibExt

example :
    (fun n : ℝ => opxD 3 n {v | (∃ t ∈ Set.Icc 0 2, v 0 = t ∧ v 1 = 3 * t + 1) ∧
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ∧ v 2 = i * 4}) =Θ[Filter.atTop] (fun n : ℝ => n ^ (5 / 2 : ℝ)) := by
  refine (opxD_graph_stack_isTheta (a := 2) (b := 3) (c := 4) (f := fun t => 3 * t + 1)
    (by norm_num) (by norm_num) ?_ ?_).1
  · intro s _ t _ h
    dsimp
    linarith
  · intro s _ t _ h
    exact (div_le_iff₀ (sub_pos.mpr h)).2 (by linarith)

example :
    (fun n : ℝ => opxD 3 n {v | (∃ t ∈ Set.Icc 0 1, v 0 = t ∧ v 1 = t ^ 2) ∧
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ 3 ∧ v 2 = i * 2}) =Θ[Filter.atTop] (fun n : ℝ => n ^ (8 / 3 : ℝ)) := by
  refine (opxD_graph_stack_isTheta (a := 1) (b := 2) (c := 2) (f := fun t => t ^ 2)
    (by norm_num) (by norm_num) ?_ ?_).2
  · intro s hs t _ h
    exact pow_lt_pow_left₀ h hs.1 (by decide)
  · intro s hs t ht h
    apply (div_le_iff₀ (sub_pos.mpr h)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 2 - (s + t) by linarith [hs.2, ht.2])]
