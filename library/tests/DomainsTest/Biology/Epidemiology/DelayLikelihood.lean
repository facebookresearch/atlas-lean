/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.DelayLikelihood
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests of the censored and truncated likelihood of delays, with exponentially distributed
delays: the factors and their memorylessness, the onset-to-death and serial-interval likelihoods,
`cond_eq_delayLikelihood` and `untruncated_div_eq_cond_iff` on an actual model of independent
delays, the joint conditional probability of two censored observations, and why the maximum and the
condition `vU > v*` are needed; and `cond_eq_delayLikelihood` for gamma delays, the source's
family. -/

open MeasureTheory ProbabilityTheory Set Real
open Domains.Biology.Epidemiology.DelayLikelihood
open Domains.Biology.Epidemiology.DelayLikelihood.DelayObservation

namespace DomainsTest.Biology.Epidemiology.DelayLikelihood

/-! ### Exponential delays -/

-- The density and the distribution function of the exponential law of rate `r`, as functions of
-- the parameter `r`.
noncomputable def expDensity (r : ℝ) : ℝ → ℝ := exponentialPDFReal r

noncomputable def expCDF (r : ℝ) : ℝ → ℝ := fun x ↦ cdf (expMeasure r) x

theorem expDensity_of_nonneg {r x : ℝ} (hx : 0 ≤ x) : expDensity r x = r * exp (-(r * x)) := by
  simp [expDensity, exponentialPDFReal, gammaPDFReal, hx]

theorem expCDF_of_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    expCDF r x = 1 - exp (-(r * x)) := by
  simp [expCDF, cdf_expMeasure_eq hr, hx]

theorem one_sub_expCDF {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) : 1 - expCDF r x = exp (-(r * x)) := by
  rw [expCDF_of_nonneg hr hx, sub_sub_cancel]

theorem expCDF_of_nonpos {r x : ℝ} (hr : 0 < r) (hx : x ≤ 0) : expCDF r x = 0 := by
  rcases hx.lt_or_eq with hx | rfl
  · simp [expCDF, cdf_expMeasure_eq hr, not_le.2 hx]
  · simp [expCDF_of_nonneg hr le_rfl]

/-! ### The factors -/

-- Memorylessness: past the truncation point, the truncated factors of an exponential delay are
-- the untruncated factors of the excess over the truncation point.
example {r vstar v : ℝ} (hr : 0 < r) (h0 : 0 ≤ vstar) (h : vstar ≤ v) :
    (exact v).factor (expDensity r) (expCDF r) vstar = r * exp (-(r * (v - vstar))) := by
  rw [factor_exact, expDensity_of_nonneg (h0.trans h), one_sub_expCDF hr h0, mul_div_assoc,
    ← exp_sub]
  ring_nf

example {r vstar vL : ℝ} (hr : 0 < r) (h0 : 0 ≤ vstar) (h : vstar ≤ vL) :
    (rightCensored vL).factor (expDensity r) (expCDF r) vstar = exp (-(r * (vL - vstar))) := by
  rw [factor_rightCensored_of_le _ _ h, one_sub_expCDF hr (h0.trans h), one_sub_expCDF hr h0,
    ← exp_sub]
  ring_nf

-- A lower bound below the truncation point contributes `1`: the selection event implies it.
example {r vstar vL : ℝ} (hr : 0 < r) (h0 : 0 ≤ vstar) (h : vL ≤ vstar) :
    (rightCensored vL).factor (expDensity r) (expCDF r) vstar = 1 := by
  rw [factor_rightCensored, max_eq_right h, div_self]
  rw [one_sub_expCDF hr h0]
  exact (exp_pos _).ne'

-- A range `(1, 3]` truncated at `2`, for the rate `1`: the maximum replaces `1` by `2`.
example : (intervalCensored 1 3).factor (expDensity 1) (expCDF 1) 2 = 1 - exp (-1) := by
  rw [factor_intervalCensored, max_eq_right (by norm_num : (1 : ℝ) ≤ 2),
    expCDF_of_nonneg one_pos (by norm_num), one_sub_expCDF one_pos (by norm_num),
    expCDF_of_nonneg one_pos (by norm_num)]
  rw [show 1 - exp (-(1 * 3)) - (1 - exp (-(1 * 2))) = exp (-(1 * 2)) - exp (-(1 * 3)) by ring,
    sub_div, div_self (exp_pos _).ne', ← exp_sub]
  norm_num

-- Without the maximum, the same range would get `(F 3 - F 1) / (1 - F 2) > 1`, which is no
-- probability.
example : 1 < (expCDF 1 3 - expCDF 1 1) / (1 - expCDF 1 2) := by
  rw [expCDF_of_nonneg one_pos (by norm_num), expCDF_of_nonneg one_pos (by norm_num),
    one_sub_expCDF one_pos (by norm_num), one_lt_div (exp_pos _)]
  have h1 : exp (-(1 * 3)) < exp (-(1 * 2)) := exp_lt_exp.2 (by norm_num)
  have h2 : exp (-(1 * 2)) < exp (-(1 * 1)) := exp_lt_exp.2 (by norm_num)
  have h3 : exp (-(1 * 2)) + exp (-(1 * 3)) < exp (-(1 * 1)) := by
    have : exp (-(1 * 2)) * 2 < exp (-(1 * 1)) := by
      rw [show -(1 * 2 : ℝ) = -(1 * 1) + -1 by norm_num, exp_add]
      have : exp (-1 : ℝ) * 2 < 1 := by
        have := add_one_lt_exp (one_ne_zero (α := ℝ))
        rw [exp_neg, inv_mul_lt_iff₀ (exp_pos 1)]
        linarith
      nlinarith [exp_pos (-(1 * 1) : ℝ)]
    linarith
  linarith

-- A range below the truncation point has a negative factor, while its conditional probability is
-- `0`: this is why `cond_eq_delayLikelihood` asks for `vU > v*`.
example : (intervalCensored 0 1).factor (expDensity 1) (expCDF 1) 2 < 0 := by
  rw [factor_intervalCensored, max_eq_right (by norm_num : (0 : ℝ) ≤ 2)]
  apply div_neg_of_neg_of_pos
  · rw [expCDF_of_nonneg one_pos (by norm_num), expCDF_of_nonneg one_pos (by norm_num)]
    have : exp (-(1 * 2)) < exp (-(1 * 1)) := exp_lt_exp.2 (by norm_num)
    linarith
  · rw [one_sub_expCDF one_pos (by norm_num)]
    exact exp_pos _

/-! ### The likelihoods of the source -/

-- Two exact onset-to-death delays, `20` and `30` days, and one lower bound, `10` days, for the
-- rate `1 / 20`.
example :
    delayLikelihood (fun r ↦ expDensity r) (fun r ↦ expCDF r)
        (Sum.elim (fun a : Fin 2 ↦ exact (![20, 30] a)) fun _ : Fin 1 ↦ rightCensored 10) 0
        (1 / 20) =
      1 / 20 * exp (-1) * (1 / 20 * exp (-(3 / 2))) * exp (-(1 / 2)) := by
  rw [delayLikelihood_onsetToDeath fun x hx ↦ expCDF_of_nonpos (by norm_num) hx]
  simp only [Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [expDensity_of_nonneg (by norm_num), expDensity_of_nonneg (by norm_num),
    one_sub_expCDF (by norm_num) (by norm_num)]
  norm_num

-- One exact serial interval, `7` days, truncated at `2`, and one range `(3, 9]` with no bound
-- (`s* = 0`), for the rate `1 / 7`.
example :
    delayLikelihood (fun r ↦ expDensity r) (fun r ↦ expCDF r)
        (Sum.elim (fun _ : Fin 1 ↦ exact 7) fun _ : Fin 1 ↦ intervalCensored 3 9)
        (Sum.elim (fun _ ↦ 2) fun _ ↦ 0) (1 / 7) =
      1 / 7 * exp (-(5 / 7)) * (exp (-(3 / 7)) - exp (-(9 / 7))) := by
  rw [delayLikelihood_serialInterval]
  simp only [Fin.prod_univ_one, Sum.elim_inl, Sum.elim_inr,
    max_eq_left (by norm_num : (0 : ℝ) ≤ 3)]
  rw [expDensity_of_nonneg (by norm_num), one_sub_expCDF (by norm_num) (by norm_num),
    expCDF_of_nonneg (by norm_num) (by norm_num), expCDF_of_nonneg (by norm_num) (by norm_num),
    expCDF_of_nonpos (by norm_num) le_rfl, sub_zero, div_one, mul_div_assoc, ← exp_sub]
  ring_nf

/-! ### An actual model of independent delays -/

section Model

variable {A B : Type*} [Fintype A] [Fintype B] {r : ℝ}

-- Independent exponential delays, as the coordinates of the product law.
theorem model (hr : 0 < r) :
    (∀ j, HasLaw (fun ω : A ⊕ B → ℝ ↦ ω j) (expMeasure r) (Measure.pi fun _ ↦ expMeasure r)) ∧
      iIndepFun (fun j (ω : A ⊕ B → ℝ) ↦ ω j) (Measure.pi fun _ ↦ expMeasure r) := by
  have := isProbabilityMeasure_expMeasure hr
  exact ⟨fun j ↦ (measurePreserving_eval (fun _ : A ⊕ B ↦ expMeasure r) j).hasLaw,
    iIndepFun_pi fun _ ↦ aemeasurable_id⟩

theorem expCDF_strictMonoOn (hr : 0 < r) : StrictMonoOn (expCDF r) (Ici 0) := by
  intro x hx y hy hxy
  rw [expCDF_of_nonneg hr hx, expCDF_of_nonneg hr hy]
  have : exp (-(r * y)) < exp (-(r * x)) := exp_lt_exp.2 (by nlinarith)
  linarith

-- The hypotheses of `cond_eq_delayLikelihood` hold for independent exponential delays; each
-- example below applies it to them.

-- Memorylessness of the conditional probability: `P(V > 3 | V > 2) = exp (-r)`.
example (hr : 0 < r) (j : A ⊕ B) :
    ((Measure.pi fun _ : A ⊕ B ↦ expMeasure r)[|(fun ω ↦ ω j) ⁻¹' Ioi 2]).real
      ((fun ω ↦ ω j) ⁻¹' Ioi 3) = exp (-r) := by
  have := isProbabilityMeasure_expMeasure hr
  have h := cond_eq_delayLikelihood (f := fun r ↦ expDensity r) (F := fun r ↦ expCDF r) (θ := r)
    (μ := expMeasure r) (V := fun j (ω : A ⊕ B → ℝ) ↦ ω j) (measurable_exponentialPDFReal r)
    (fun x ↦ exponentialPDFReal_nonneg hr x) rfl (fun _ ↦ rfl) (model hr).1 (model hr).2
  rw [h.1 j 2 3, factor_rightCensored_of_le _ _ (by norm_num),
    one_sub_expCDF hr (by norm_num), one_sub_expCDF hr (by norm_num), ← exp_sub]
  ring_nf

-- Memorylessness of the conditional law: given `V > 2`, the excess `V - 2` is again exponential of
-- rate `r`, with the density `r * exp (-(r * (x - 2)))` at `x > 2`.
example (hr : 0 < r) (j : A ⊕ B) :
    ((Measure.pi fun _ : A ⊕ B ↦ expMeasure r)[|(fun ω ↦ ω j) ⁻¹' Ioi 2]).map (fun ω ↦ ω j) =
      volume.withDensity fun x ↦
        ENNReal.ofReal ((Ioi 2).indicator (fun x ↦ r * exp (-(r * (x - 2)))) x) := by
  have := isProbabilityMeasure_expMeasure hr
  have h := cond_eq_delayLikelihood (f := fun r ↦ expDensity r) (F := fun r ↦ expCDF r) (θ := r)
    (μ := expMeasure r) (V := fun j (ω : A ⊕ B → ℝ) ↦ ω j) (measurable_exponentialPDFReal r)
    (fun x ↦ exponentialPDFReal_nonneg hr x) rfl (fun _ ↦ rfl) (model hr).1 (model hr).2
  rw [h.2.2.1 j 2]
  congr 1
  funext x
  by_cases hx : x ∈ Ioi 2
  · rw [indicator_of_mem hx, indicator_of_mem hx, factor_exact,
      expDensity_of_nonneg (by linarith [mem_Ioi.1 hx]), one_sub_expCDF hr (by norm_num),
      mul_div_assoc, ← exp_sub]
    ring_nf
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

-- Exponential delays lie in `[0, ∞)`, so conditioning on `V > 0` changes nothing.
example (hr : 0 < r) (j : A ⊕ B) :
    (Measure.pi fun _ : A ⊕ B ↦ expMeasure r)[|(fun ω ↦ ω j) ⁻¹' Ioi 0] =
      Measure.pi fun _ ↦ expMeasure r := by
  have := isProbabilityMeasure_expMeasure hr
  have h := cond_eq_delayLikelihood (f := fun r ↦ expDensity r) (F := fun r ↦ expCDF r) (θ := r)
    (μ := expMeasure r) (V := fun j (ω : A ⊕ B → ℝ) ↦ ω j) (measurable_exponentialPDFReal r)
    (fun x ↦ exponentialPDFReal_nonneg hr x) rfl (fun _ ↦ rfl) (model hr).1 (model hr).2
  refine (h.2.2.2.1 fun x hx ↦ ?_).2 j
  simp [expDensity, exponentialPDFReal, gammaPDFReal, not_le.2 hx]

-- Two censored observations truncated at `2`: `V > 3` and `1 < V ≤ 4`. Their joint conditional
-- probability is the product `exp (-r) * (1 - exp (-(2 * r)))` of their factors.
example (hr : 0 < r) :
    (Measure.pi fun _ : Fin 0 ⊕ Fin 2 ↦ expMeasure r)[|{ω | ∀ j, 2 < ω j}]
        {ω | (fun a ↦ ω (.inl a)) ∈ univ ∧
          ∀ b, ω (.inr b) ∈ (![rightCensored 3, intervalCensored 1 4] b).event} =
      ENNReal.ofReal (exp (-r) * (1 - exp (-(2 * r)))) := by
  have := isProbabilityMeasure_expMeasure hr
  have h := cond_eq_delayLikelihood (f := fun r ↦ expDensity r) (F := fun r ↦ expCDF r) (θ := r)
    (μ := expMeasure r) (V := fun j (ω : Fin 0 ⊕ Fin 2 → ℝ) ↦ ω j) (measurable_exponentialPDFReal r)
    (fun x ↦ exponentialPDFReal_nonneg hr x) rfl (fun _ ↦ rfl) (model hr).1 (model hr).2
  rw [h.2.2.2.2 (fun _ ↦ 2) ![rightCensored 3, intervalCensored 1 4]
    (fun b v ↦ by fin_cases b <;> simp)
    (fun b vL vU h ↦ by
      fin_cases b
      · simp at h
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          intervalCensored.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        norm_num)
    univ MeasurableSet.univ]
  have hsel : (univ : Set (Fin 0 → ℝ)) ∩ {v | ∀ a : Fin 0, (2 : ℝ) < v a} = univ := by
    ext v
    simp
  rw [hsel, Measure.restrict_univ]
  simp_rw [delayLikelihood_sum_elim, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  rw [lintegral_const, volume_pi, Measure.pi_of_empty (x := isEmptyElim),
    measure_univ, mul_one]
  congr 1
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [factor_rightCensored_of_le _ _ (by norm_num), factor_intervalCensored,
    max_eq_right (by norm_num : (1 : ℝ) ≤ 2), one_sub_expCDF hr (by norm_num),
    one_sub_expCDF hr (by norm_num), expCDF_of_nonneg hr (by norm_num),
    expCDF_of_nonneg hr (by norm_num)]
  rw [show 1 - exp (-(r * 4)) - (1 - exp (-(r * 2))) = exp (-(r * 2)) - exp (-(r * 4)) by ring,
    sub_div, div_self (exp_pos _).ne', ← exp_sub, ← exp_sub]
  ring_nf

-- One exact observation truncated at `2` and no censored one: the probability that it exceeds `3`,
-- given its selection, is the integral of its likelihood `r * exp (-(r * x)) / exp (-(r * 2))` over
-- `(3, ∞)`, which is `exp (-r)`.
example (hr : 0 < r) :
    (Measure.pi fun _ : Fin 1 ⊕ Fin 0 ↦ expMeasure r)[|{ω | ∀ j, 2 < ω j}]
        {ω | (fun a ↦ ω (.inl a)) ∈ {v : Fin 1 → ℝ | 3 < v 0} ∧
          ∀ b, ω (.inr b) ∈ ((![] : Fin 0 → DelayObservation) b).event} =
      ENNReal.ofReal (exp (-r)) := by
  have := isProbabilityMeasure_expMeasure hr
  have h := cond_eq_delayLikelihood (f := fun r ↦ expDensity r) (F := fun r ↦ expCDF r) (θ := r)
    (μ := expMeasure r) (V := fun j (ω : Fin 1 ⊕ Fin 0 → ℝ) ↦ ω j) (measurable_exponentialPDFReal r)
    (fun x ↦ exponentialPDFReal_nonneg hr x) rfl (fun _ ↦ rfl) (model hr).1 (model hr).2
  rw [h.2.2.2.2 (fun _ ↦ 2) ![] (fun b ↦ b.elim0) (fun b ↦ b.elim0) {v | 3 < v 0}
    (measurableSet_lt measurable_const (measurable_pi_apply 0))]
  -- The selection of the exact observation is implied by `3 < v 0`.
  have hsel : {v : Fin 1 → ℝ | 3 < v 0} ∩ {v | ∀ a : Fin 1, (2 : ℝ) < v a} =
      MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Ioi 3 := by
    ext v
    simp only [mem_inter_iff, mem_ofPred_eq, Fin.forall_fin_one, mem_preimage,
      MeasurableEquiv.funUnique_apply, mem_Ioi]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    have h3 : (3 : ℝ) < v 0 := h
    linarith
  have hlik : ∀ v : Fin 1 → ℝ,
      delayLikelihood (fun r ↦ expDensity r) (fun r ↦ expCDF r)
          (Sum.elim (fun a ↦ exact (v a)) ![]) (fun _ ↦ 2) r =
        expDensity r (MeasurableEquiv.funUnique (Fin 1) ℝ v) / (1 - expCDF r 2) := by
    intro v
    rw [delayLikelihood_sum_elim]
    simp
  simp_rw [hsel, hlik]
  refine ((volume_preserving_funUnique (Fin 1) ℝ).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    (fun x ↦ ENNReal.ofReal (expDensity r x / (1 - expCDF r 2))) (Ioi 3)).trans ?_
  -- On `ℝ`: the integral of the density over `(3, ∞)` is `P(V > 3) = exp (-(r * 3))`.
  show ∫⁻ x in Ioi 3, ENNReal.ofReal (expDensity r x / (1 - expCDF r 2)) = _
  have hpt : (fun x ↦ ENNReal.ofReal (expDensity r x / (1 - expCDF r 2))) =
      fun x ↦ ENNReal.ofReal (expDensity r x) * ENNReal.ofReal ((1 - expCDF r 2)⁻¹) := by
    funext x
    rw [div_eq_mul_inv,
      ENNReal.ofReal_mul (show 0 ≤ expDensity r x from exponentialPDFReal_nonneg hr x)]
  rw [hpt, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have hIoi : ∫⁻ x in Ioi 3, ENNReal.ofReal (expDensity r x) = ENNReal.ofReal (exp (-(r * 3))) := by
    have h3 := (cdf (expMeasure r)).measure_Ioi (tendsto_cdf_atTop _) 3
    rw [measure_cdf, expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Ioi] at h3
    rw [show (fun x ↦ ENNReal.ofReal (expDensity r x)) = gammaPDF 1 r from rfl, h3]
    exact congrArg ENNReal.ofReal (one_sub_expCDF hr (by norm_num))
  rw [hIoi, ← ENNReal.ofReal_mul (exp_pos _).le, one_sub_expCDF hr (by norm_num), ← exp_neg,
    ← exp_add]
  ring_nf

/-! ### Gamma delays, the source's family -/

-- The source's delays are gamma with unknown parameters; here `θ = (a, r)`, shape and rate. The
-- hypotheses of `cond_eq_delayLikelihood` hold, and the delays lie in `[0, ∞)`.
example {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (j : A ⊕ B) (vstar vL : ℝ) :
    ((Measure.pi fun _ : A ⊕ B ↦ gammaMeasure a r)[|(fun ω ↦ ω j) ⁻¹' Ioi vstar]).real
        ((fun ω ↦ ω j) ⁻¹' Ioi vL) =
      (1 - cdf (gammaMeasure a r) (max vL vstar)) / (1 - cdf (gammaMeasure a r) vstar) ∧
    (Measure.pi fun _ : A ⊕ B ↦ gammaMeasure a r)[|(fun ω ↦ ω j) ⁻¹' Ioi 0] =
      Measure.pi fun _ ↦ gammaMeasure a r := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have h := cond_eq_delayLikelihood (f := fun θ : ℝ × ℝ ↦ gammaPDFReal θ.1 θ.2)
    (F := fun θ x ↦ cdf (gammaMeasure θ.1 θ.2) x) (θ := (a, r)) (μ := gammaMeasure a r)
    (V := fun j (ω : A ⊕ B → ℝ) ↦ ω j) (measurable_gammaPDFReal a r)
    (gammaPDFReal_nonneg ha hr) rfl (fun _ ↦ rfl)
    (fun j ↦ (measurePreserving_eval (fun _ : A ⊕ B ↦ gammaMeasure a r) j).hasLaw)
    (iIndepFun_pi fun _ ↦ aemeasurable_id)
  refine ⟨h.1 j vstar vL, (h.2.2.2.1 fun x hx ↦ ?_).2 j⟩
  simp [gammaPDFReal, not_le.2 hx]

/-! ### Dividing the untruncated factor by the selection probability -/

-- If inclusion requires `V > 2`, the observation `V > 1` has conditional probability `1`, while
-- the naive factor `(1 - F 1) / (1 - F 2)` is `exp r > 1`.
example (hr : 0 < r) (j : A ⊕ B) :
    ((Measure.pi fun _ : A ⊕ B ↦ expMeasure r)[|(fun ω ↦ ω j) ⁻¹' Ioi 2]).real
        ((fun ω ↦ ω j) ⁻¹' Ioi 1) = 1 ∧
      (1 - expCDF r 1) / (1 - expCDF r 2) = exp r ∧ 1 < (1 - expCDF r 1) / (1 - expCDF r 2) := by
  have := isProbabilityMeasure_expMeasure hr
  have h := untruncated_div_eq_cond_iff ((model (A := A) (B := B) hr).1 j) (fun _ ↦ rfl)
    (expCDF_strictMonoOn hr)
  refine ⟨h.2.2.1, ?_, h.2.2.2⟩
  rw [one_sub_expCDF hr (by norm_num), one_sub_expCDF hr (by norm_num), ← exp_sub]
  ring_nf

-- The naive factor of the lower bound `1` with truncation at `2` is not the conditional
-- probability, while that of the lower bound `3` is.
example (hr : 0 < r) (j : A ⊕ B) :
    (1 - expCDF r 1) / (1 - expCDF r 2) ≠
        ((Measure.pi fun _ : A ⊕ B ↦ expMeasure r)[|(fun ω ↦ ω j) ⁻¹' Ioi 2]).real
          ((fun ω ↦ ω j) ⁻¹' Ioi 1) ∧
      (1 - expCDF r 3) / (1 - expCDF r 2) =
        ((Measure.pi fun _ : A ⊕ B ↦ expMeasure r)[|(fun ω ↦ ω j) ⁻¹' Ioi 2]).real
          ((fun ω ↦ ω j) ⁻¹' Ioi 3) := by
  have := isProbabilityMeasure_expMeasure hr
  have h := (untruncated_div_eq_cond_iff ((model (A := A) (B := B) hr).1 j) (fun _ ↦ rfl)
    (expCDF_strictMonoOn hr)).1
  exact ⟨fun h' ↦ absurd ((h 2 1 (by norm_num)).1 h') (by norm_num),
    (h 2 3 (by norm_num)).2 (by norm_num)⟩

end Model

end DomainsTest.Biology.Epidemiology.DelayLikelihood
