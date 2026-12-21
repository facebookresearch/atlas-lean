/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.CoevolvingRockPaperScissors
import Mathlib.Tactic.NormNum

/-! # Even cycles and nonextinction for coevolving payoffs -/

open WantedExt.Biology.CoevolvingRockPaperScissorsWanted MeasureTheory

-- Four strategies: the wrap-around edge remains oriented, and opposite actions tie.
example (μ : ℝ) : payoff 4 μ (fun _ ↦ 1 / 4) 0 3 = 1 ∧
    payoff 4 μ (fun _ ↦ 1 / 4) 0 2 = 0 := by
  norm_num [payoff]

-- At four strategies the nonextinction conclusion holds for every solution, not only one choice.
example : ∀ᵐ z ∂relativeVolume 3, ∀ y : ℝ → State 4,
    MathlibExt.Biology.Dynamics.Replicator.IsSolution (jointFitness 4 1) y → y 0 = z →
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → InInterior 4 (y t) ∧ ∀ i, δ ≤ y t i := by
  filter_upwards [ae_recurrent_coevolvingRockPaperScissors 3 (by decide) 1 zero_lt_one]
    with z hz y hy h0
  exact (hz.2.2 y hy h0).2.1
