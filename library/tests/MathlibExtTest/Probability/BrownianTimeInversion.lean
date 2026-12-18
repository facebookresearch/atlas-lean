/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BrownianTimeInversion
import MathlibExt.Probability.Distributions.GaussianTail
import Mathlib.Tactic

/-! # Reciprocal times, the singular endpoint, and a genuine Brownian tail event -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.BrownianTimeInversion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

-- Inverting twice recovers the original path simultaneously, including its initial value.
example (h : IsBrownianReal B P) : let X (t : ℝ≥0) ω := (t : ℝ) * B (1 / t) ω
    IsBrownianReal (fun (t : ℝ≥0) ω ↦ (t : ℝ) * X (1 / t) ω) P ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ) * X (1 / t) ω = B t ω) := by
  refine ⟨h.timeInversion.timeInversion, ?_⟩
  filter_upwards [h.eval_zero_ae_eq_zero] with ω hω t
  obtain rfl | ht := eq_or_ne t 0
  · simp [hω]
  · simp [one_div, ht]

example (h : IsBrownianReal B P) : ∀ᵐ ω ∂P,
    Tendsto (fun n : ℕ ↦ B n ω / (n : ℝ)) atTop (𝓝 0) := by
  filter_upwards [h.ae_div_time_tendsto_zero] with ω hω
  exact hω.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))

-- An event that looks at arbitrarily late integer observations really is tail measurable.
private def below : Set (ℝ≥0 → ℝ) := {b | ∀ᶠ n : ℕ in atTop, b n ≤ 0}

private lemma below_tail : MeasurableSet[realPathTail] below := by
  apply MeasurableSpace.measurableSet_iInf.2; intro r
  let C := {b : ℝ≥0 → ℝ | ∀ᶠ n : ℕ in atTop, b (n - r) ≤ 0}
  have hc : C = ⋃ N : ℕ, ⋂ n ≥ N, {b : ℝ≥0 → ℝ | b (n - r) ≤ 0} := by
    ext b; simp [C, eventually_atTop]
  refine MeasurableSpace.measurableSet_comap.2 ⟨C, ?_, ?_⟩
  · rw [hc]; exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_le (measurable_pi_apply _) measurable_const
  · ext b
    change (∀ᶠ n : ℕ in atTop, b (r + (n - r)) ≤ 0) ↔ ∀ᶠ n : ℕ in atTop, b n ≤ 0
    apply eventually_congr
    obtain ⟨N, hN⟩ := exists_nat_ge r
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [add_tsub_cancel_of_le (hN.trans (Nat.cast_le.2 hn))]

-- Starting from any fixed x, the path cannot eventually stay nonpositive at the integers.
example (h : IsBrownianReal B P) (x : ℝ) :
    ∀ᵐ ω ∂P, ∃ᶠ n : ℕ in atTop, 0 < x + B n ω := by
  have : IsProbabilityMeasure P := (h.hasLaw_eval 1).isProbabilityMeasure
  let F (N : ℕ) := {ω | ∀ n ≥ N, B (n : ℕ) ω ≤ 0}
  have he : {ω | (fun t ↦ B t ω) ∈ below} = ⋃ N, F N := by ext; simp [below, F, eventually_atTop]
  have hmono : Monotone F := fun _ _ hab _ hω n hn ↦ hω n (hab.trans hn)
  have hle : P {ω | (fun t ↦ B t ω) ∈ below} ≤ 1 / 2 := by
    rw [he, hmono.measure_iUnion]; apply iSup_le; intro N
    have hs : F N ⊆ {ω | B (N + 1 : ℕ) ω ≤ 0} := fun _ hω ↦ hω (N + 1) (by omega)
    apply (measure_mono hs).trans_eq
    rw [(h.hasLaw_eval (N + 1 : ℕ)).measure_eq (p := fun z : ℝ ↦ z ≤ 0) measurableSet_Iic]
    change gaussianReal 0 (N + 1 : ℕ) (Iic (0 : ℝ)) = _
    rw [← compl_Ioi]
    rw [measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ,
      gaussianReal_Ioi_zero (by positivity), ENNReal.sub_half ENNReal.one_ne_top]
  rcases h.tail_zero_one_all_starts below_tail with h0 | h1
  · rw [ae_iff]
    simpa only [below, mem_ofPred_eq, not_frequently, not_lt] using h0 x
  · have hz := h1 0; simp only [zero_add] at hz
    rw [hz] at hle; norm_num at hle

end MathlibExtTest.Probability.BrownianTimeInversion
