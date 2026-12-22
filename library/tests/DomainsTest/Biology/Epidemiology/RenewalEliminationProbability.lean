/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.RenewalEliminationProbability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Tests of the elimination probability under a renewal model with gamma posterior, on the model
with the one-day serial interval `w_1 = 1`, the prior `Gam(1, 1)` and windows of one day, and the
curve with one case on each of days `1` and `2` and none after: the total infectiousness, the
window, the zero extension, the next-day incidence law, the conjugate posterior (and the vanishing
likelihood of a window day with no infectiousness and a case), the negative binomial predictive and
its mean, the elimination probabilities `z_1 = 1/4`, `z_2 = 4/9` and `z_3 = 1` as infinite
products, and the declaration time `t_95 = 3`. -/

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.Epidemiology.RenewalEliminationProbability

namespace DomainsTest.Biology.Epidemiology.RenewalEliminationProbability

open RenewalGammaModel

/-! ### The fixtures -/

-- The one-day serial interval: `w_1 = 1` and `w_u = 0` for `u ≠ 1`.
noncomputable def oneDayWeights : ℕ → ℝ := fun u => if u = 1 then 1 else 0

-- The renewal model with the one-day serial interval, the prior `Gam(1, 1)` and windows of one
-- day.
noncomputable def oneDayModel : RenewalGammaModel where
  w := oneDayWeights
  w_nonneg u := by unfold oneDayWeights; split_ifs <;> norm_num
  a := 1
  a_pos := one_pos
  c := 1
  c_pos := one_pos
  k := 1

-- One case on each of days `1` and `2`, none after.
def twoCaseCurve : ℕ → ℕ := fun u => if u = 1 ∨ u = 2 then 1 else 0

-- With the one-day serial interval, `Λ_s = I_{s-1}` for `s ≥ 2` and `Λ_s = 0` for `s ≤ 1`.
theorem totalInfectiousness_oneDayWeights (I : ℕ → ℕ) (s : ℕ) :
    totalInfectiousness oneDayWeights I s = if 2 ≤ s then (I (s - 1) : ℝ) else 0 := by
  unfold totalInfectiousness oneDayWeights
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq']
  simp only [mem_Ico]
  by_cases hs : 2 ≤ s
  · rw [ite_eq_left ⟨le_rfl, hs⟩, ite_eq_left hs]
  · rw [ite_eq_right (by omega), ite_eq_right hs]

/-! ### The definitions -/

example : totalInfectiousness oneDayWeights twoCaseCurve 3 = 1 := by
  rw [totalInfectiousness_oneDayWeights]
  norm_num [twoCaseCurve]

example : totalInfectiousness oneDayWeights twoCaseCurve 1 = 0 := by
  rw [totalInfectiousness_oneDayWeights]
  norm_num

/-- The window of length `3` at day `5` is `{3, 4, 5}`; at day `1` it is cut at day `1`. -/
example : window 3 5 = {3, 4, 5} ∧ window 3 1 = {1} := by
  decide

example : zeroExtend twoCaseCurve 1 1 = 1 ∧ zeroExtend twoCaseCurve 1 2 = 0 := by
  decide

example : extendHistory (fun i : Iic 2 => twoCaseCurve i) 2 = 1 ∧
    extendHistory (fun i : Iic 2 => twoCaseCurve i) 3 = 0 := by
  simp [extendHistory, twoCaseCurve]

-- The window of day `2` is `{2}`.
theorem window_oneDayModel_two : window oneDayModel.k 2 = {2} := by
  decide

-- The posterior shape of day `2`: `α = 1 + I_2 = 2`.
theorem posteriorShape_two : oneDayModel.posteriorShape twoCaseCurve 2 = 2 := by
  rw [posteriorShape, window_oneDayModel_two, sum_singleton]
  norm_num [oneDayModel, twoCaseCurve]

-- The posterior scale of day `2`: `β = 1 / (1 + Λ_2) = 1 / 2`.
theorem posteriorScale_two : oneDayModel.posteriorScale twoCaseCurve 2 = 1 / 2 := by
  rw [posteriorScale, window_oneDayModel_two, sum_singleton]
  change (1 + totalInfectiousness oneDayWeights twoCaseCurve 2)⁻¹ = 1 / 2
  rw [totalInfectiousness_oneDayWeights]
  norm_num [twoCaseCurve]

/-- The next-day incidence law: given the counts up to day `2`, the count of day `3` is Poisson of
mean `Λ_3 R = R`, so it is `1` with probability `R e^{-R}` for `R ≥ 0`. -/
example {R : ℝ} (hR : 0 ≤ R) :
    (oneDayModel.incidenceKernel R 2 (fun i => twoCaseCurve i)).real {1} = R * Real.exp (-R) := by
  change (poissonMeasure _).real {1} = _
  have hΛ : totalInfectiousness oneDayModel.w
      (extendHistory fun i : Iic 2 => twoCaseCurve i) (2 + 1) = 1 := by
    change totalInfectiousness oneDayWeights _ 3 = 1
    rw [totalInfectiousness_oneDayWeights]
    norm_num [extendHistory, twoCaseCurve]
  rw [poissonMeasure_real_singleton, hΛ, one_mul, Real.coe_toNNReal _ hR]
  simp [mul_comm]

/-! ### The conjugate posterior -/

/-- The likelihood of the window `{2}`: the count `I_2 = 1` is Poisson of mean `Λ_2 R = R`. -/
example {R : ℝ} (hR : 0 ≤ R) :
    oneDayModel.windowLikelihood twoCaseCurve 2 R = Real.exp (-R) * R := by
  rw [windowLikelihood_eq_prod _ _ _ hR, window_oneDayModel_two, prod_singleton]
  change MathlibExt.Biology.Omics.HierarchicalCount.poissonExposureLik
    (totalInfectiousness oneDayWeights twoCaseCurve 2) (twoCaseCurve 2) R = _
  rw [totalInfectiousness_oneDayWeights]
  norm_num [twoCaseCurve, MathlibExt.Biology.Omics.HierarchicalCount.poissonExposureLik]

/-- The condition of conjugacy holds at day `2`, and the posterior density of `R` is that of
`Gam(2, 1/2)`, Mathlib's `gammaPDFReal 2 2`. -/
example (R : ℝ) :
    oneDayModel.windowLikelihood twoCaseCurve 2 R * gammaPDFReal 1 1 R /
        ∫ r, oneDayModel.windowLikelihood twoCaseCurve 2 r ∂gammaMeasure 1 1 =
      gammaPDFReal 2 2 R := by
  have h := (oneDayModel.hasProd_eliminationProbability twoCaseCurve 2).1 (fun u hu hΛ => by
    rw [window_oneDayModel_two, mem_singleton] at hu
    subst hu
    change totalInfectiousness oneDayWeights twoCaseCurve 2 = 0 at hΛ
    rw [totalInfectiousness_oneDayWeights] at hΛ
    norm_num [twoCaseCurve] at hΛ) R
  rwa [posteriorShape_two, posteriorScale_two, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h

/-- At day `1` the window `{1}` has `Λ_1 = 0` and a case, so its likelihood vanishes. -/
example (R : ℝ) : oneDayModel.windowLikelihood twoCaseCurve 1 R = 0 := by
  refine oneDayModel.windowLikelihood_eq_zero ⟨1, by decide, ?_, by decide⟩ R
  change totalInfectiousness oneDayWeights twoCaseCurve 1 = 0
  rw [totalInfectiousness_oneDayWeights]
  norm_num

/-- The posterior `Gam(2, 1/2)` has mean `α β = 1`. -/
example : ∫ R, R ∂gammaMeasure (oneDayModel.posteriorShape twoCaseCurve 2)
      (oneDayModel.posteriorScale twoCaseCurve 2)⁻¹ = 1 := by
  rw [(oneDayModel.hasProd_eliminationProbability twoCaseCurve 2).2.1, posteriorShape_two,
    posteriorScale_two]
  norm_num

/-! ### The negative binomial predictive -/

-- The parameter of the predictive of day `3`: `p = Λ_3 β / (1 + Λ_3 β) = 1 / 3`.
theorem predictiveProb_two : oneDayModel.predictiveProb twoCaseCurve 2 = 1 / 3 := by
  rw [predictiveProb, posteriorScale_two]
  change totalInfectiousness oneDayWeights twoCaseCurve 3 * (1 / 2) /
    (1 + totalInfectiousness oneDayWeights twoCaseCurve 3 * (1 / 2)) = 1 / 3
  rw [totalInfectiousness_oneDayWeights]
  norm_num [twoCaseCurve]

/-- The predictive of day `3` is `NB(2, 1/3)`: it puts mass `2 · (2/3)² · (1/3) = 8/27` on the
count `1`. -/
example : (oneDayModel.posteriorPredictive 2 fun i => twoCaseCurve i).real {1} = 8 / 27 := by
  rw [(oneDayModel.hasProd_eliminationProbability twoCaseCurve 2).2.2.1, posteriorShape_two,
    predictiveProb_two, negBinomialPMF]
  norm_num [ascPochhammer_one]

/-- The predictive of day `3` has mean `Λ_3 α β = 1`. -/
example : ∫ y, (y : ℝ) ∂(oneDayModel.posteriorPredictive 2 fun i => twoCaseCurve i) = 1 := by
  rw [(oneDayModel.hasProd_eliminationProbability twoCaseCurve 2).2.2.2.1, posteriorShape_two,
    posteriorScale_two]
  change totalInfectiousness oneDayWeights twoCaseCurve 3 * (2 * (1 / 2)) = 1
  rw [totalInfectiousness_oneDayWeights]
  norm_num [twoCaseCurve]

/-! ### The elimination probabilities -/

-- Along the curve extended by zeros after day `s`, every factor after day `s` is `1`, as
-- `Λ_{s+i+1} = 0` for `i ≥ 1`.
theorem eliminationFactor_zeroExtend_succ (s i : ℕ) :
    oneDayModel.eliminationFactor (zeroExtend twoCaseCurve s) (s + (i + 1)) = 1 := by
  have hΛ :
      totalInfectiousness oneDayModel.w (zeroExtend twoCaseCurve s) (s + (i + 1) + 1) = 0 := by
    change totalInfectiousness oneDayWeights _ _ = 0
    rw [totalInfectiousness_oneDayWeights, ite_eq_left (by omega)]
    simp [zeroExtend]
  rw [eliminationFactor, hΛ, zero_mul, zero_div, add_zero, Real.one_rpow]

-- So `z_s` is the factor of day `s`.
theorem eliminationProbability_eq_factor (s : ℕ) :
    oneDayModel.eliminationProbability twoCaseCurve s =
      oneDayModel.eliminationFactor twoCaseCurve s := by
  have h := (oneDayModel.hasProd_eliminationProbability twoCaseCurve s).2.2.2.2.1
  have hf : (fun i => oneDayModel.eliminationFactor (zeroExtend twoCaseCurve s) (s + i)) =
      fun i => if i = 0 then oneDayModel.eliminationFactor twoCaseCurve s else 1 := by
    funext i
    rcases i with _ | i
    · simpa using oneDayModel.eliminationFactor_zeroExtend_self twoCaseCurve s
    · simpa using eliminationFactor_zeroExtend_succ s i
  rw [hf] at h
  exact h.unique (hasProd_ite_eq 0 _)

-- `z_1 = (1 + 1)^(-2) = 1/4`: on day `1`, `α = 2`, `β = 1` and `Î_2 = Λ_2 α β = 2`.
theorem eliminationProbability_one : oneDayModel.eliminationProbability twoCaseCurve 1 = 1 / 4 := by
  rw [eliminationProbability_eq_factor, eliminationFactor]
  have hw : window oneDayModel.k 1 = {1} := by decide
  rw [posteriorShape, posteriorScale, hw, sum_singleton, sum_singleton]
  change (1 + totalInfectiousness oneDayWeights twoCaseCurve 2 *
      ((1 + (twoCaseCurve 1 : ℝ)) * (1 + totalInfectiousness oneDayWeights twoCaseCurve 1)⁻¹) /
      (1 + (twoCaseCurve 1 : ℝ))) ^ (-(1 + (twoCaseCurve 1 : ℝ))) = 1 / 4
  rw [totalInfectiousness_oneDayWeights, totalInfectiousness_oneDayWeights]
  norm_num [twoCaseCurve]

-- `z_2 = (1 + 1/2)^(-2) = 4/9`: on day `2`, `α = 2`, `β = 1/2` and `Î_3 = Λ_3 α β = 1`.
theorem eliminationProbability_two : oneDayModel.eliminationProbability twoCaseCurve 2 = 4 / 9 := by
  rw [eliminationProbability_eq_factor, eliminationFactor, posteriorShape_two, posteriorScale_two]
  change (1 + totalInfectiousness oneDayWeights twoCaseCurve 3 * (2 * (1 / 2)) / 2) ^ (-(2 : ℝ)) =
    4 / 9
  rw [totalInfectiousness_oneDayWeights]
  norm_num [twoCaseCurve]

-- `z_3 = 1`: no case on day `3`, so `Λ_4 = 0` and every factor is `1`.
theorem eliminationProbability_three : oneDayModel.eliminationProbability twoCaseCurve 3 = 1 := by
  rw [eliminationProbability_eq_factor, eliminationFactor]
  have hΛ : totalInfectiousness oneDayModel.w twoCaseCurve (3 + 1) = 0 := by
    change totalInfectiousness oneDayWeights _ 4 = 0
    rw [totalInfectiousness_oneDayWeights]
    norm_num [twoCaseCurve]
  rw [hΛ, zero_mul, zero_div, add_zero, Real.one_rpow]

/-! ### The declaration time -/

/-- With confidence `95%` the outbreak is declared over on day `3`: `z_1 = 1/4` and `z_2 = 4/9`
are below `0.95` and `z_3 = 1` is not. -/
example : oneDayModel.declarationTime 95 twoCaseCurve = 3 := by
  have h3 : 3 ∈ {i : ℕ | 1 ≤ i ∧
      oneDayModel.eliminationProbability twoCaseCurve i ∈ Set.Ici ((95 : ℝ) / 100)} := by
    refine ⟨by norm_num, ?_⟩
    rw [Set.mem_Ici, eliminationProbability_three]
    norm_num
  have hinf : sInf {i : ℕ | 1 ≤ i ∧
      oneDayModel.eliminationProbability twoCaseCurve i ∈ Set.Ici ((95 : ℝ) / 100)} = 3 := by
    refine le_antisymm (Nat.sInf_le h3) (le_csInf ⟨3, h3⟩ fun i ⟨hi1, hi⟩ => ?_)
    by_contra hlt
    rw [Set.mem_Ici] at hi
    interval_cases i
    · rw [eliminationProbability_one] at hi
      norm_num at hi
    · rw [eliminationProbability_two] at hi
      norm_num at hi
  rw [declarationTime, hittingAfter_def]
  simp only
  rw [ite_eq_left ⟨3, h3⟩, hinf]
  rfl

example (μ : ℝ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => ℕ)) (oneDayModel.declarationTime μ) :=
  (oneDayModel.hasProd_eliminationProbability twoCaseCurve 2).2.2.2.2.2 μ

end DomainsTest.Biology.Epidemiology.RenewalEliminationProbability
