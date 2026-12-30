/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PopulationProcessExistsNotAeTendstoZeroOrAtTop

/-!
# Tests for the failure of almost sure convergence under conditioning on small size alone
-/

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.PopulationProcess Set
open scoped ENNReal NNReal Topology

namespace MathlibExtTest.Probability.PopulationProcessExistsNotAeTendstoZeroOrAtTop

/-- The bound at the thresholds `1` and `5 / 2` only, with one constant that serves both. -/
example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (X : ℕ → Ω → ℝ≥0) (δ : ℝ≥0), 0 < δ ∧
      (∀ n, 0 < μ {ω | X n ω ∈ Ioc 0 1} →
        (δ : ℝ≥0∞) ≤ μ[⋃ r, {ω | X r ω = 0} | {ω | X n ω ∈ Ioc 0 1}]) ∧
      (∀ n, 0 < μ {ω | X n ω ∈ Ioc 0 (5 / 2)} →
        (δ : ℝ≥0∞) ≤ μ[⋃ r, {ω | X r ω = 0} | {ω | X n ω ∈ Ioc 0 (5 / 2)}]) ∧
      ¬(∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 0) ∨
        Tendsto (fun n => X n ω) atTop atTop) := by
  obtain ⟨Ω, _, μ, hμ, X, -, -, hb, hX⟩ := exists_not_ae_tendsto_zero_or_atTop
  obtain ⟨δ₁, h₁, hb₁⟩ := hb 1 le_rfl
  obtain ⟨δ₂, h₂, hb₂⟩ := hb (5 / 2) (by rw [one_le_div₀ two_pos]; norm_num)
  exact ⟨Ω, _, μ, hμ, X, min δ₁ δ₂, lt_min h₁ h₂,
    fun n hn => (ENNReal.coe_le_coe.mpr (min_le_left _ _)).trans (hb₁ n hn),
    fun n hn => (ENNReal.coe_le_coe.mpr (min_le_right _ _)).trans (hb₂ n hn), hX⟩

/-- A size sequence that stays above every threshold from some time on tends to infinity. -/
private lemma tendsto_atTop_of_eventually_gt {x : ℕ → ℝ≥0}
    (h : ∀ m : ℕ, ∀ᶠ n in atTop, (m : ℝ≥0) + 1 < x n) : Tendsto x atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨m, hm⟩ := exists_nat_ge b
  exact (h m).mono fun n hn => hm.trans ((le_add_of_nonneg_right zero_le_one).trans hn.le)

/-- The hypotheses are met on events of positive probability: for some threshold `m ≥ 1` the
process has size in `(0, m]` at infinitely many times with positive probability. Such a size has
positive probability at some time, and at each such time extinction has positive probability
conditional on it. -/
example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (X : ℕ → Ω → ℝ≥0) (m : ℝ≥0), 1 ≤ m ∧
      μ {ω | ∃ᶠ n in atTop, X n ω ∈ Ioc 0 m} ≠ 0 ∧
      (∃ n, 0 < μ {ω | X n ω ∈ Ioc 0 m}) ∧
      ∀ n, 0 < μ {ω | X n ω ∈ Ioc 0 m} →
        0 < μ[⋃ r, {ω | X r ω = 0} | {ω | X n ω ∈ Ioc 0 m}] := by
  obtain ⟨Ω, _, μ, hμ, X, -, habs, hb, hX⟩ := exists_not_ae_tendsto_zero_or_atTop
  have key : ∃ m : ℕ, μ {ω | ∃ᶠ n in atTop, X n ω ∈ Ioc 0 ((m : ℝ≥0) + 1)} ≠ 0 := by
    by_contra! hnull
    refine hX ?_
    filter_upwards [ae_all_iff.mpr fun m : ℕ => measure_eq_zero_iff_ae_notMem.mp (hnull m)]
      with ω hω
    by_cases h0 : ∃ i, X i ω = 0
    · obtain ⟨i, hi⟩ := h0
      exact Or.inl (tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop i] with j hj using (habs ω i j hj hi).symm))
    · refine Or.inr (tendsto_atTop_of_eventually_gt fun m => ?_)
      refine (not_frequently.mp (hω m)).mono fun n hn => ?_
      by_contra hle
      exact hn ⟨pos_iff_ne_zero.mpr fun h => h0 ⟨n, h⟩, not_lt.mp hle⟩
  obtain ⟨m, hm⟩ := key
  have hm1 : (1 : ℝ≥0) ≤ m + 1 := le_add_of_nonneg_left zero_le
  obtain ⟨n, hn⟩ : ∃ n, 0 < μ {ω | X n ω ∈ Ioc 0 ((m : ℝ≥0) + 1)} := by
    by_contra! hnull
    refine hm (measure_mono_null (fun ω hω => ?_)
      (measure_iUnion_null fun n => le_zero_iff.mp (hnull n)))
    obtain ⟨n, hn⟩ := Frequently.exists hω
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨δ, hδ, hbound⟩ := hb _ hm1
  exact ⟨Ω, _, μ, hμ, X, m + 1, hm1, hm, ⟨n, hn⟩,
    fun k hk => (ENNReal.coe_pos.mpr hδ).trans_le (hbound k hk)⟩

end MathlibExtTest.Probability.PopulationProcessExistsNotAeTendstoZeroOrAtTop
