/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.RevenueCurve
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum

/-! # The single-bidder bound for a bidder that is not regular

The density `bimodal t = 8 t² - 8 t + 7/3` on `[0, 1]` is continuous, positive and integrates
to `1`, but its revenue curve is not concave, so `integral_payment_mul_density_le_revenueCurve`
does not apply to it. The bound `integral_payment_mul_density_le_of_concave` still applies
with the concave majorant `q ↦ q` of its posted-price revenues. Removing the majorization
hypothesis breaks the bound.
-/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

namespace MathlibExtTest.GameTheory.MechanismDesign.ExAnteRelaxation.SingleAgent

/-- A bimodal density on `[0, 1]`. -/
noncomputable def bimodal (t : ℝ) : ℝ := 8 * t ^ 2 - 8 * t + 7 / 3

theorem bimodal_pos {t : ℝ} : 0 < bimodal t := by
  unfold bimodal; nlinarith [sq_nonneg (2 * t - 1)]

theorem continuousOn_bimodal : ContinuousOn bimodal (Icc 0 1) := by
  unfold bimodal; fun_prop

theorem integral_bimodal (v : ℝ) :
    ∫ t in (0 : ℝ)..v, bimodal t = 8 / 3 * v ^ 3 - 4 * v ^ 2 + 7 / 3 * v := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) v,
      HasDerivAt (fun x : ℝ => 8 / 3 * x ^ 3 - 4 * x ^ 2 + 7 / 3 * x) (bimodal x) x := by
    intro x _
    have h := ((HasDerivAt.const_mul (8 / 3 : ℝ) (hasDerivAt_pow 3 x)).sub
      (HasDerivAt.const_mul (4 : ℝ) (hasDerivAt_pow 2 x))).add
      (HasDerivAt.const_mul (7 / 3 : ℝ) (hasDerivAt_id x))
    convert h using 1
    · rfl
    · unfold bimodal; norm_num; ring
  have hc : Continuous bimodal := by unfold bimodal; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 v)]
  ring

theorem integral_bimodal_one : ∫ t in (0 : ℝ)..1, bimodal t = 1 := by
  rw [integral_bimodal]; norm_num

/-- The bimodal density is not regular: its revenue curve takes the values `0`, `5/32` and `1/4`
at the quantiles `1`, `5/8` and `1/2` (prices `0`, `1/4` and `1/2`), below the chord. -/
theorem not_isRegularDensity_bimodal : ¬ IsRegularDensity bimodal 0 1 := by
  rintro ⟨R, hR, hconc⟩
  have h0 := hR 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hR (1 / 4) ⟨by norm_num, by norm_num⟩
  have h2 := hR (1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [survival, integral_bimodal] at h0 h1 h2
  norm_num at h0 h1 h2
  have hc := hconc.2 (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
    (show (1 / 2 : ℝ) ∈ Icc 0 1 from ⟨by norm_num, by norm_num⟩)
    (show (0 : ℝ) ≤ 1 / 4 by norm_num) (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hc
  norm_num at hc
  linarith

/-- Every posted price in `[0, 1]` earns at most its sale probability, so `q ↦ q` is a concave
majorant of the bimodal bidder's posted-price revenues. -/
theorem le_survival_bimodal {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    v * (1 - ∫ s in (0 : ℝ)..v, bimodal s) ≤ 1 - ∫ s in (0 : ℝ)..v, bimodal s := by
  have hS := survival_mem continuousOn_bimodal (fun _ _ => bimodal_pos) integral_bimodal_one
    zero_lt_one hv
  simp only [survival] at hS
  nlinarith [hS.1, hv.2]

/-! ### The bound for a bidder that is not regular -/

-- Every interim-IC, interim-IR mechanism earns at most its ex ante sale probability.
example {Q P : ℝ → ℝ} (h : IsIncentiveCompatibleOn Q P 0 1)
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, Q t ∈ Icc (0 : ℝ) 1) (hU : 0 ≤ truthfulUtility Q P 0) :
    ∫ t in (0 : ℝ)..1, P t * bimodal t ≤ ∫ t in (0 : ℝ)..1, Q t * bimodal t :=
  integral_payment_mul_density_le_of_concave (R := id) zero_lt_one continuousOn_bimodal
    (fun _ _ => bimodal_pos) integral_bimodal_one h hQ hU (concaveOn_id (convex_Icc 0 1))
    le_rfl fun _ hv => le_survival_bimodal hv

-- The posted price `1/2` earns `1/4` and sells with probability `1/2`.
example : ∫ t in (0 : ℝ)..1, postedPricePayment (1 / 2) t * bimodal t = 1 / 4 := by
  rw [integral_postedPricePayment_mul_density ⟨by norm_num, by norm_num⟩ continuousOn_bimodal
    integral_bimodal_one, integral_bimodal]
  norm_num

/-! ### Negative check -/

-- The majorization hypothesis cannot be dropped: `R = 0` is concave with `R 0 ≥ 0`, but the
-- posted price `1/2` earns `1/4 > 0 = R (1/2)`.
example : ConcaveOn ℝ (Icc 0 1) (fun _ : ℝ => (0 : ℝ)) ∧
    (fun _ : ℝ => (0 : ℝ)) (∫ t in (0 : ℝ)..1, postedPriceAlloc (1 / 2) t * bimodal t) <
      ∫ t in (0 : ℝ)..1, postedPricePayment (1 / 2) t * bimodal t := by
  refine ⟨concaveOn_const 0 (convex_Icc 0 1), ?_⟩
  rw [integral_postedPricePayment_mul_density ⟨by norm_num, by norm_num⟩ continuousOn_bimodal
    integral_bimodal_one, integral_bimodal]
  norm_num

end MathlibExtTest.GameTheory.MechanismDesign.ExAnteRelaxation.SingleAgent
