/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.TwoStateStationaryMass

/-! # Two-state limiting masses, including transient states -/

@[expose] public section

open Filter Topology

example (P : StochasticMatrix 1) (u : StochasticMatrix.Distribution 1)
    (h : ∀ i j, Tendsto (fun t => P.matPow t i j) atTop (𝓝 (u.val j)))
    (h₀₁ : P.prob 0 1 = 1 / 3) (h₁₀ : P.prob 1 0 = 2 / 3) : u.val 1 = 1 / 3 := by
  rw [(P.second_mass_of_tendsto_rows h).2, h₀₁, h₁₀]
  norm_num

example (P : StochasticMatrix 1) (u : StochasticMatrix.Distribution 1)
    (h : ∀ i j, Tendsto (fun t => P.matPow t i j) atTop (𝓝 (u.val j)))
    (h₁₀ : P.prob 1 0 = 0) : u.val 1 = 1 := by
  obtain ⟨hd, hu⟩ := P.second_mass_of_tendsto_rows h
  rw [h₁₀, add_zero] at hd hu
  exact hu.trans (div_self hd.ne')
