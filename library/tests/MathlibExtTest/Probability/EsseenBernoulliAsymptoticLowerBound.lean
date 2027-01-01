/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EsseenBernoulliAsymptoticLowerBound

/-!
# Esseen’s lower bound in normalized units

The example applies `esseenBernoulliAsymptoticLowerBound_holds` to obtain one fixed mean-zero,
variance-one two-point law: for every `c < esseenConstant` and every threshold `N`, there is a
positive `n ≥ N` with `c ≤ √n Δₙ / β₃`.
-/

open MeasureTheory BerryEsseenConstant BerryEsseenModel

example : ∃ μ : Measure ℝ, IsBernoulliLaw μ ∧ ∀ c < esseenConstant, ∀ N : ℕ,
    ∃ n : ℕ+, N ≤ n.1 ∧ c ≤ Real.sqrt (n.1 : ℝ) * kolmogorovError μ n / thirdMoment μ := by
  obtain ⟨μ, hμ, h⟩ := BerryEsseenWanted.esseenBernoulliAsymptoticLowerBound_holds
  refine ⟨μ, hμ, ?_⟩
  intro c hc N
  obtain ⟨n, hn, hbound⟩ := h (esseenConstant - c) (sub_pos.mpr hc) N
  rw [sub_sub_cancel] at hbound
  have hpos : 0 < (n.1 : ℝ) := Nat.cast_pos.mpr n.2
  refine ⟨n, hn, (le_div_iff₀ (thirdMoment_positive hμ.1)).mpr ?_⟩
  simpa only [mul_comm (Real.sqrt _)] using (div_le_iff₀ (Real.sqrt_pos.mpr hpos)).mp hbound
