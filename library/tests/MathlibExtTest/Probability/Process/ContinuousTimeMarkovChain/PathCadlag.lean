/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.PathCadlag
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for càdlàg paths of finite continuous-time Markov chains

The zero generator, whose jump times are infinite from the first jump on, so that every path is
càdlàg; and a two-state rate matrix, whose paths are càdlàg almost surely and whose
non-explosive step sequences form a measurable set.
-/

open Matrix ProbabilityTheory MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.Process.ContinuousTimeMarkovChain.PathCadlag

-- Under the zero generator every holding time is infinite, so the jump times are infinite from
-- the first jump on, and every path is càdlàg.
example (ω : ℕ → (Fin 2 → Fin 2) × ℝ) :
    IsCadlag (ctmcPath (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 ω) := by
  refine isCadlag_ctmcPath_of_tendsto (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [ctmcJumpTime, ctmcHoldingTime]

-- A two-state chain with rate `2` from `0` to `1` and rate `3` back.
example : ∀ᵐ ω ∂ctmcInputMeasure (Q := !![(-2 : ℝ), 2; 3, -3])
    ⟨fun i j h => by fin_cases i <;> fin_cases j <;> simp_all,
      fun i => by fin_cases i <;> simp [Fin.sum_univ_two]⟩,
    IsCadlag (ctmcPath !![(-2 : ℝ), 2; 3, -3] 1 ω) :=
  IsRateMatrix.ae_isCadlag_ctmcPath _ 1

example : MeasurableSet {ω : ℕ → (Fin 2 → Fin 2) × ℝ |
    Tendsto (ctmcJumpTime !![(-2 : ℝ), 2; 3, -3] 0 ω) atTop (𝓝 ∞)} :=
  measurableSet_tendsto_ctmcJumpTime 0

end MathlibExtTest.Probability.Process.ContinuousTimeMarkovChain.PathCadlag
