/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FlockingMinimizerBallOWR14751Problem005

namespace MathlibExtTest.Analysis.FlockingMinimizerBallOWR14751Problem005

open MathlibExt.Analysis.FlockingMinimizerBallOWR14751Problem005Wanted

open MeasureTheory

example : ∃ M : ℝ, ∀ m : ℝ, M < m →
    ∀ ρ, IsMinimizer (1 / 2) m ρ → ∀ᵐ x, ρ x = 0 ∨ ρ x = 1 := by
  obtain ⟨M,hM⟩ := largeMassMinimizersAreBalls_holds (1 / 2) (by positivity)
  refine ⟨M, ?_⟩
  intro m hm ρ hρ
  obtain ⟨c,r,h⟩ := hM m hm ρ hρ
  filter_upwards [h] with x hx
  rw [hx]
  by_cases hmem : x ∈ Metric.ball c r
  · exact Or.inr (Set.indicator_of_mem hmem _)
  · exact Or.inl (Set.indicator_of_notMem hmem _)

example : ∃ M : ℝ, ∀ m : ℝ, M < m →
    ∀ ρ, IsMinimizer 5 m ρ → ∃ R : ℝ, ∀ᵐ x, R ≤ ‖x‖ → ρ x = 0 := by
  obtain ⟨M,hM⟩ := largeMassMinimizersAreBalls_holds 5 (by positivity)
  refine ⟨M, ?_⟩
  intro m hm ρ hρ
  obtain ⟨c,r,h⟩ := hM m hm ρ hρ
  refine ⟨r + ‖c‖, ?_⟩
  filter_upwards [h] with x hx
  intro hfar
  rw [hx]
  apply Set.indicator_of_notMem
  intro hmem
  have hbound := dist_triangle x c 0
  rw [dist_zero_right, dist_zero_right] at hbound
  exact ((add_lt_add_left (Metric.mem_ball.mp hmem) ‖c‖).not_ge
    (hfar.trans hbound))

end MathlibExtTest.Analysis.FlockingMinimizerBallOWR14751Problem005
