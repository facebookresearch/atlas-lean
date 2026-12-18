/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Actuarial.ProspectiveReserve
import MathlibExt.Probability.Distributions.CompetingExponentialClocks

/-! # Tests for the prospective reserve as a conditional expected present value -/

open Domains.Economics.Actuarial MeasureTheory ProbabilityTheory Set

/-- Without interest, a death at `1` before the term `2` pays the benefit `2` after one year of
survival payments `1` less premiums `3`; a death at `3` pays two years of them and the endowment
`5`. -/
example : twoStateFutureLoss (fun _ => 0) (fun _ => 2) (fun _ => 1) (fun _ => 3) 2 5 0 1 = 0 ∧
    twoStateFutureLoss (fun _ => 0) (fun _ => 2) (fun _ => 1) (fun _ => 3) 2 5 0 3 = 1 := by
  norm_num [twoStateFutureLoss]

/-- The maturity boundary: with no interest and no survival payments or premiums, a death at the
term `x = n = 2`, after `t = 1`, earns the death benefit `2`, not the endowment `5`. -/
example : twoStateFutureLoss (fun _ => 0) (fun _ => 2) (fun _ => 0) (fun _ => 0) 2 5 1 2 = 2 := by
  norm_num [twoStateFutureLoss]

-- The exponential law of rate `1` has `P(τ > x) = exp (-x)` for `x ≥ 0`.
private theorem prospectiveReserveTest_expMeasure_Ioi {x : ℝ} (hx : 0 ≤ x) :
    expMeasure 1 (Ioi x) = ENNReal.ofReal (Real.exp (-x)) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  rw [← ofReal_measureReal (measure_ne_top _ _), expMeasure_real_Ioi_of_nonneg one_pos hx,
    one_mul]

-- An exponential lifetime of rate `1` has the hazard rate `1` on every `[0, n]`, so it meets the
-- theorem's hypothesis.
private theorem prospectiveReserveTest_hazard (n : ℝ) : ∀ t ∈ Icc 0 n, ∀ s ∈ Icc t n,
    (expMeasure 1)[{x : ℝ | s < id x} | {x : ℝ | t < id x}] =
      ENNReal.ofReal (Real.exp (-∫ _ in t..s, (1 : ℝ))) := by
  intro t ht s hs
  have hinter : {x : ℝ | t < id x} ∩ {x : ℝ | s < id x} = Ioi s := by
    ext x
    simp only [id, mem_inter_iff, mem_ofPred_eq, mem_Ioi]
    exact ⟨fun h => h.2, fun h => ⟨hs.1.trans_lt h, h⟩⟩
  rw [cond_apply (show MeasurableSet {x : ℝ | t < id x} from measurableSet_Ioi), hinter,
    show {x : ℝ | t < id x} = Ioi t from rfl, prospectiveReserveTest_expMeasure_Ioi ht.1,
    prospectiveReserveTest_expMeasure_Ioi (ht.1.trans hs.1),
    ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_mul (inv_nonneg.2 (Real.exp_pos _).le), intervalIntegral.integral_const,
    smul_eq_mul, mul_one, ← Real.exp_neg, ← Real.exp_add]
  ring_nf

/-- Non-vacuity: for the exponential lifetime of rate `1`, with no interest, a death benefit `2`
up to the term `1` and nothing else, the conditional expected present value at time `0` is the
reserve `V(0) = ∫₀¹ e^{-s} 2 ds = 2 (1 - e^{-1})`. -/
example : ∫ x, twoStateFutureLoss (fun _ => 0) (fun _ => 2) (fun _ => 0) (fun _ => 0) 1 0 0 (id x)
    ∂(expMeasure 1)[|{x : ℝ | 0 < id x}] = 2 * (1 - Real.exp (-1)) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have h := (integral_cond_twoStateFutureLoss_eq_twoStateReserve (P := expMeasure 1) (τ := id)
    measurable_id (δ := fun _ => 0) (μ := fun _ => 1) (b := fun _ => 2) (g := fun _ => 0)
    (π := fun _ => 0) (n := 1) 0 continuousOn_const continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const (prospectiveReserveTest_hazard 1)).1 0
    ⟨le_rfl, zero_le_one⟩
  rw [h.2.2]
  simp only [twoStateReserve, Pi.sub_apply, sub_self, sub_zero, zero_add,
    intervalIntegral.integral_const, smul_eq_mul, mul_one, mul_zero, add_zero, one_mul]
  have hd (s : ℝ) : HasDerivAt (fun s => -(Real.exp (-s) * 2)) (Real.exp (-s) * 2) s := by
    have := ((hasDerivAt_neg s).exp.mul_const 2).neg
    convert this using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (((Real.continuous_exp.comp continuous_neg).mul continuous_const).intervalIntegrable _ _)]
  simp only [neg_zero, Real.exp_zero]
  ring

/-- The same conditional expected present value computed from the exponential law directly: the
future loss is `2` on `τ ≤ 1` and `0` otherwise, and `P(0 < τ ≤ 1) / P(τ > 0) = 1 - e^{-1}`. -/
example : ∫ x, twoStateFutureLoss (fun _ => 0) (fun _ => 2) (fun _ => 0) (fun _ => 0) 1 0 0 (id x)
    ∂(expMeasure 1)[|{x : ℝ | 0 < id x}] = 2 * (1 - Real.exp (-1)) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hL : (fun x : ℝ => twoStateFutureLoss (fun _ => 0) (fun _ => 2) (fun _ => 0) (fun _ => 0) 1
      0 0 (id x)) = (Iic 1).indicator fun _ => (2 : ℝ) := by
    funext x
    by_cases hx : x ≤ 1
    · simp [twoStateFutureLoss, hx, not_lt.2 hx]
    · simp [twoStateFutureLoss, hx, not_le.1 hx]
  have hset : {x : ℝ | 0 < id x} ∩ Iic 1 = Ioi 0 \ Ioi 1 := by
    ext x
    simp only [id, mem_inter_iff, mem_ofPred_eq, mem_Iic, mem_sdiff, mem_Ioi, not_lt]
  have h1 : Real.exp (-1) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    norm_num
  rw [hL, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, measureReal_def,
    cond_apply (show MeasurableSet {x : ℝ | 0 < id x} from measurableSet_Ioi), hset,
    show {x : ℝ | 0 < id x} = Ioi 0 from rfl,
    measure_sdiff (Ioi_subset_Ioi zero_le_one) measurableSet_Ioi.nullMeasurableSet
      (measure_ne_top _ _), prospectiveReserveTest_expMeasure_Ioi le_rfl,
    prospectiveReserveTest_expMeasure_Ioi zero_le_one, neg_zero, Real.exp_zero,
    ENNReal.ofReal_one, inv_one, one_mul, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.toReal_ofReal (sub_nonneg.2 h1)]
  ring

/-- The uniqueness clause at work: with no interest, a contract that pays `1` at death up to the
term `1` and the endowment `1` at the term pays `1` on every path, and the constant `1` solves
Thiele's equation `W' = 0 - μ (1 - W)` with `W(1) = 1`; so the conditional expected present value
is `1` at every `t ∈ [0, 1]`. -/
example (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ x, twoStateFutureLoss (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 0) 1 1 t (id x)
      ∂(expMeasure 1)[|{x : ℝ | t < id x}] = 1 := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have h := (integral_cond_twoStateFutureLoss_eq_twoStateReserve (P := expMeasure 1) (τ := id)
    measurable_id (δ := fun _ => 0) (μ := fun _ => 1) (b := fun _ => 1) (g := fun _ => 0)
    (π := fun _ => 0) (n := 1) 1 continuousOn_const continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const (prospectiveReserveTest_hazard 1)).2.2.2.2
    (fun _ => 1) continuousOn_const (fun x _ => by simpa using hasDerivAt_const x (1 : ℝ)) rfl
    t ht
  exact h.symm
