/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.LowDegreeLikelihoodRatio
import Mathlib.MeasureTheory.Measure.DiracProba

/-! # Tests for `MathlibExt.Probability.Statistics.LowDegreeLikelihoodRatio` -/

open MeasureTheory Filter Topology
open MathlibExt.Probability.Statistics

namespace MathlibExtTest.Probability.Statistics.LowDegreeLikelihoodRatio

/-! ### The advantage is at least one -/

-- The constant `1` lies in every `V^{≤D}`, has `E_Q[1²] = 1` and `E_P[1] = 1`, so the maximum
-- defining the advantage is at least `1`.
example (T : TestingProblem) (n D : ℕ) : 1 ≤ T.lowDegreeAdvantage n D := by
  set Q : Measure (Fin (T.dim n) → ℝ) := (T.null n : Measure (Fin (T.dim n) → ℝ)) with hQ
  set P : Measure (Fin (T.dim n) → ℝ) := (T.planted n : Measure (Fin (T.dim n) → ℝ)) with hP
  let one : Lp ℝ 2 Q := (memLp_const (1 : ℝ)).toLp _
  have hQone : ⇑one =ᵐ[Q] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
  have hPone : ⇑one =ᵐ[P] fun _ => (1 : ℝ) := (T.absolutelyContinuous n).ae_eq hQone
  have hmem : one ∈ lowDegreeSubspace Q D := ⟨1, by simp, by
    filter_upwards [hQone] with y hy
    rw [hy, map_one]⟩
  have hsq : ∫ y, one y ^ 2 ∂Q = 1 := by
    have h : (fun y => one y ^ 2) =ᵐ[Q] fun _ => (1 : ℝ) :=
      hQone.mono fun y hy => by simp only [hy, one_pow]
    rw [integral_congr_ae h]
    simp
  have hmean : ∫ y, one y ∂P = 1 := by
    rw [integral_congr_ae hPone]
    simp
  refine (T.isGreatest_lowDegreeAdvantage n D).2 ⟨one, hmem, by rw [hsq]; norm_num, ?_⟩
  rw [hmean, hsq, Real.sqrt_one, div_one]

/-! ### Detection -/

-- Strong detection implies weak detection, with `ε = 1/2`.
example {N : ℕ → ℕ} (Q P : ∀ n, ProbabilityMeasure (Fin (N n) → ℝ))
    (h : StrongDetection Q P) : WeakDetection Q P := by
  obtain ⟨R, hR, ht⟩ := h
  refine ⟨R, hR, 1 / 2, by norm_num, ?_⟩
  have ht' : Tendsto (fun n => ((Q n (R n) + P n (R n)ᶜ : NNReal) : ℝ)) atTop
      (𝓝 ((0 : NNReal) : ℝ)) := (NNReal.continuous_coe.tendsto 0).comp ht
  rw [NNReal.coe_zero] at ht'
  filter_upwards [ht'.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
  push_cast at hn
  linarith

-- When the planted and null distributions agree, no test detects even weakly: every test has
-- `Q(R) + Q(Rᶜ) = 1`.
example {N : ℕ → ℕ} (Q : ∀ n, ProbabilityMeasure (Fin (N n) → ℝ)) : ¬WeakDetection Q Q := by
  rintro ⟨R, hR, ε, hε, h⟩
  obtain ⟨n, hn⟩ := h.exists
  have h1 : ((Q n (R n) + Q n (R n)ᶜ : NNReal) : ENNReal) = 1 := by
    rw [ENNReal.coe_add, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, prob_add_prob_compl (hR n)]
  have h2 : (Q n (R n) + Q n (R n)ᶜ : NNReal) = 1 := by exact_mod_cast h1
  have hsum : ((Q n (R n) : ℝ) + Q n (R n)ᶜ) = 1 := by exact_mod_cast h2
  linarith

-- Two Dirac masses at different points are strongly detected by the test that rejects the
-- planted point.
example : StrongDetection (N := fun _ => 1) (fun _ => diracProba 0) (fun _ => diracProba 1) := by
  have hR : MeasurableSet {y : Fin 1 → ℝ | y 0 = 1} :=
    measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  refine ⟨fun _ => {y | y 0 = 1}, fun _ => hR, ?_⟩
  have h₀ : diracProba (0 : Fin 1 → ℝ) {y | y 0 = 1} = 0 := by
    rw [← ENNReal.coe_eq_zero, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      diracProba_toMeasure_apply' _ hR]
    simp
  have h₁ : diracProba (1 : Fin 1 → ℝ) {y | y 0 = 1}ᶜ = 0 := by
    rw [← ENNReal.coe_eq_zero, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      diracProba_toMeasure_apply' _ hR.compl]
    simp
  simp only [h₀, h₁, add_zero]
  exact tendsto_const_nhds

end MathlibExtTest.Probability.Statistics.LowDegreeLikelihoodRatio
