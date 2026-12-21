/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SeveralVariables.HartogsFigureOne

open MathlibExt.SeveralComplexVariables Metric Set

variable (k : ℕ+) (a b : Ioo (0 : ℝ) 1) (z : ℂ) (w : Fin k → ℂ)

-- On the annular side the entire open unit polydisc is available in the remaining coordinates.
example (hz : (a : ℝ) < ‖z‖) (hz' : ‖z‖ < 1) :
    (z, w) ∈ hartogsFigureOne k a b ↔ ∀ i, ‖w i‖ < 1 := by
  suffices (z, w) ∈ hartogsFigureOne k a b ↔ w ∈ ball 0 1 by
    simpa [ball_pi _ zero_lt_one, mem_ball] using this
  exact ⟨fun h => (hartogsFigureOne_subset k a b h).2,
    fun hw => Or.inl ⟨by simp [mem_ball, mem_closedBall, hz', hz], hw⟩⟩

-- At the inner boundary of the annulus only the smaller, open polydisc remains.
example (hz : ‖z‖ = (a : ℝ)) :
    (z, w) ∈ hartogsFigureOne k a b ↔ ∀ i, ‖w i‖ < (b : ℝ) := by
  simp [hartogsFigureOne, ball_pi _ b.property.1, mem_ball, mem_closedBall, hz, a.property.2]
