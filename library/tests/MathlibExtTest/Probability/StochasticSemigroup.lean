/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StochasticSemigroup
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Stochastic semigroups on a point mass

The identity semigroup for the point mass at `false` attracts every density. It sweeps
from the other singleton but not from the whole space.
-/

open Filter MeasureTheory ProbabilityTheory StochasticSemigroup

namespace MathlibExtTest.Probability.StochasticSemigroup

noncomputable section

private abbrev μ : Measure Bool := Measure.dirac false

private def stationary : StochasticSemigroup μ where
  op _ := ContinuousLinearMap.id ℝ _
  op_zero _ := rfl
  op_add _ _ _ := rfl
  continuous_orbit _ := continuous_const
  map_density _ _ hf := hf

private abbrev unitDensity : Lp ℝ 1 μ := Lp.const 1 μ (1 : ℝ)

private lemma unitDensity_isDensity : IsDensity unitDensity := by
  constructor
  · apply (Lp.coeFn_nonneg _).mp
    filter_upwards [Lp.coeFn_const 1 μ (1 : ℝ)] with x hx
    rw [hx]
    exact zero_le_one
  · simp [unitDensity, Lp.norm_const, μ, measureReal_def]

private lemma attracts : stationary.Attracts unitDensity := by
  refine ⟨unitDensity_isDensity, fun f hf => ?_⟩
  have heq : f = unitDensity := by
    apply Lp.ext
    have h : f false = 1 := by simpa [μ] using hf.integral_eq_one
    exact (ae_eq_dirac f).trans (by rw [h]; exact (Lp.coeFn_const 1 μ (1 : ℝ)).symm)
  rw [heq]
  exact tendsto_const_nhds

example : ∃! g, stationary.IsInvariantDensity g := by
  have hs : stationary.IsAsymptoticallyStable := ⟨unitDensity, attracts⟩
  exact hs.existsUnique_isInvariantDensity

example : stationary.IsSweeping {true} := by
  rw [attracts.isSweeping_iff]
  simp [μ]

example : ¬ stationary.IsSweeping Set.univ := by
  apply attracts.not_isSweeping
  rw [setIntegral_univ, unitDensity_isDensity.integral_eq_one]
  exact zero_lt_one

example : ¬ IsDensity (0 : Lp ℝ 1 μ) := by
  intro h
  simpa using h.2

end

end MathlibExtTest.Probability.StochasticSemigroup
