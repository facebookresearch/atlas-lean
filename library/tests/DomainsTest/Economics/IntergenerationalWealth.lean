/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.IntergenerationalWealth
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Tests for the intergenerational wealth recursion

With logarithmic utility (`σ = 1`), `A(r) = ρ` and `B(b) = χ`; with `σ = 2`, `A(r) = (r + ρ)/2`.
In the economy with `σ = 1`, `T = 1`, `ρ = 1`, `χ = 2` and `b = 1/2`, the effective return is
`α(r) = e^r / (e + 1)`, effective lifetime earnings are `β(r, y) = y (e^r - 1) / (r (e + 1))`
(checked at `r = 1` and `r = 2`), and at mid-life `σ_w(1, 1/2) = (e + √e) / (e + 1)` and
`σ_y(1, 1/2) = 2 (√e - 1) / (e + 1)`. For `r ≥ ρ` the coefficients of wealth at age `τ`
start at `σ_w = 1`, `σ_y = 0`, and at death `σ_w` reaches `α(r) / (1 - b)` and `σ_y y` reaches
`β(r, y) / (1 - b)`, so that `w_{n+1} = (1 - b) w_n(T)`. With no wealth and no earnings, the
population holds no wealth. A two-point law of `α` with values `4/5` and `5/4` and weights `5/9` and
`4/9` has tail exponent `1`, and a return with `α = 1` has none.
-/

namespace DomainsTest.Economics.IntergenerationalWealth

open MeasureTheory ProbabilityTheory Real Domains.Economics.IntergenerationalWealth

-- Logarithmic utility with `T = 1`, `ρ = 1`, `χ = 2` and `b = 1/2`.
private noncomputable def logParams : Params where
  T := 1
  σ := 1
  ρ := 1
  χ := 2
  b := 1 / 2
  T_pos := one_pos
  one_le_σ := le_rfl
  ρ_pos := one_pos
  χ_pos := two_pos
  b_nonneg := by norm_num
  b_lt_one := by norm_num

-- Logarithmic utility with `T = 1`, `ρ = 1`, `χ = 1` and no estate tax.
private noncomputable def unitParams : Params where
  T := 1
  σ := 1
  ρ := 1
  χ := 1
  b := 0
  T_pos := one_pos
  one_le_σ := le_rfl
  ρ_pos := one_pos
  χ_pos := one_pos
  b_nonneg := le_rfl
  b_lt_one := one_pos

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem effA_log (r : ℝ) : effA logParams r = 1 := by
  simp [effA, logParams]

private theorem bequestB_log : bequestB logParams = 2 := by
  simp [bequestB, logParams]

private theorem denom_log (r : ℝ) : denom logParams r = exp 1 + 1 := by
  simp only [denom, effA_log, bequestB_log]
  simp only [logParams]
  ring_nf

private theorem alpha_log (r : ℝ) : alpha logParams r = exp r / (exp 1 + 1) := by
  simp only [alpha, effA_log, one_mul]
  rw [integral_exp]
  simp only [logParams, exp_zero, mul_one]
  norm_num
  ring_nf

-- With logarithmic utility, `A(r) = ρ` and `B(b) = χ`.
example (r : ℝ) : (wealthRecursion logParams Ω).A r = 1 := effA_log r

example : (wealthRecursion logParams Ω).B = 2 := bequestB_log

-- `α(r) = e^r / (e + 1)`, from the form of the planned page.
example (r : ℝ) : (wealthRecursion logParams Ω).α r = exp r / (exp 1 + 1) := alpha_log r

-- `β(1, y) = y (e - 1) / (e + 1)`.
example (y : ℝ) : (wealthRecursion logParams Ω).β 1 y = y * (exp 1 - 1) / (exp 1 + 1) := by
  change beta logParams 1 y = _
  simp only [beta, denom_log, effA_log, bequestB_log]
  simp only [logParams, one_mul, mul_one, div_one, exp_neg]
  have h : 0 < exp 1 + 1 := by positivity
  field_simp
  ring

-- The denominator `e^{A(r) T} + A(r) B(b) - 1` is positive for `r ≥ ρ`.
private theorem denom_pos' (p : Params) {r : ℝ} (hr : p.ρ ≤ r) : 0 < denom p r := by
  have hσ : 0 < p.σ := lt_of_lt_of_le one_pos p.one_le_σ
  have hA : 0 < effA p r := by
    have h : effA p r = r * (1 - 1 / p.σ) + p.ρ / p.σ := by
      unfold effA
      field_simp
      ring
    rw [h]
    have h1 : 0 ≤ 1 - 1 / p.σ := by
      rw [sub_nonneg, div_le_one hσ]
      exact p.one_le_σ
    have := mul_nonneg (by linarith [p.ρ_pos] : 0 ≤ r) h1
    have := div_pos p.ρ_pos hσ
    linarith
  have hB : 0 < bequestB p := by
    have := p.χ_pos
    have : 0 < 1 - p.b := by linarith [p.b_lt_one]
    unfold bequestB
    positivity
  have h1 : 1 ≤ exp (effA p r * p.T) := one_le_exp (mul_nonneg hA.le p.T_pos.le)
  have := mul_pos hA hB
  unfold denom
  linarith

-- At birth the household holds its initial wealth: `σ_w(r, 0) = 1` and `σ_y(r, 0) = 0`.
example (p : Params) {r : ℝ} (hr : p.ρ ≤ r) : (wealthRecursion p Ω).σw r 0 = 1 := by
  change sigmaW p r 0 = 1
  simp only [sigmaW, mul_zero, exp_zero, sub_zero, one_mul]
  exact div_self (denom_pos' p hr).ne'

example (p : Params) {r : ℝ} (hr : p.ρ ≤ r) : (wealthRecursion p Ω).σy r 0 = 0 := by
  change sigmaY p r 0 = 0
  have he : exp (r * p.T) - 1 ≠ 0 := by
    have hrT := mul_pos (lt_of_lt_of_le p.ρ_pos hr) p.T_pos
    have := add_one_lt_exp (ne_of_gt hrT)
    linarith
  simp only [sigmaY, mul_zero, exp_zero, sub_zero, one_mul]
  rw [div_self he, show exp (effA p r * p.T) + effA p r * bequestB p - 1 = denom p r from rfl,
    div_self (denom_pos' p hr).ne', sub_self, mul_zero]

-- Wealth at death, net of the estate tax, is the child's initial wealth,
-- `(1 - b) w_n(T) = w_{n+1}`: `(1 - b) σ_w(r, T) = α(r)` and `(1 - b) σ_y(r, T) y = β(r, y)`.
example (p : Params) {r : ℝ} (hr : p.ρ ≤ r) :
    (1 - p.b) * (wealthRecursion p Ω).σw r p.T = (wealthRecursion p Ω).α r := by
  rw [alpha_eq Ω hr]
  change (1 - p.b) * sigmaW p r p.T = _
  simp only [sigmaW, sub_self, mul_zero, exp_zero, add_sub_cancel_left, denom]
  ring

example (p : Params) (r y : ℝ) :
    (1 - p.b) * ((wealthRecursion p Ω).σy r p.T * y) = (wealthRecursion p Ω).β r y := by
  change (1 - p.b) * (sigmaY p r p.T * y) = beta p r y
  simp only [sigmaY, beta, sub_self, mul_zero, exp_zero, add_sub_cancel_left, zero_div, sub_zero]
  ring

-- The recursion for initial wealth.
example (r y : ℕ → ℝ) (w₀ : ℝ) (n : ℕ) :
    (wealthRecursion logParams Ω).initialWealth r y w₀ (n + 1) =
      (wealthRecursion logParams Ω).α (r n) * (wealthRecursion logParams Ω).initialWealth r y w₀ n +
        (wealthRecursion logParams Ω).β (r n) (y n) := rfl

example (r y : ℕ → ℝ) (w₀ : ℝ) : (wealthRecursion logParams Ω).initialWealth r y w₀ 0 = w₀ := rfl

-- Wealth at age `τ`.
example (r y w τ : ℝ) :
    (wealthRecursion logParams Ω).wealthAtAge r y w τ =
      (wealthRecursion logParams Ω).σw r τ * w + (wealthRecursion logParams Ω).σy r τ * y := rfl

-- Under a probability measure, with no initial wealth and no earnings, the population holds no
-- wealth: `F(w) = 1` for `w ≥ 0` and `F(w) = 0` for `w < 0`.
example (p : Params) (P : Measure Ω) [IsProbabilityMeasure P] (R : Ω → ℝ) {w : ℝ} (hw : 0 ≤ w) :
    (wealthRecursion p Ω).populationWealthCDF P (fun _ => 0) R (fun _ => 0) w = 1 := by
  change 1 / p.T * ∫ τ in (0 : ℝ)..p.T,
    (P {ω | sigmaW p (R ω) τ * 0 + sigmaY p (R ω) τ * 0 ≤ w}).toReal = 1
  simp only [mul_zero, add_zero, hw, Set.ofPred_true, measure_univ, ENNReal.toReal_one,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  exact one_div_mul_cancel p.T_pos.ne'

example (p : Params) (P : Measure Ω) (R : Ω → ℝ) {w : ℝ} (hw : w < 0) :
    (wealthRecursion p Ω).populationWealthCDF P (fun _ => 0) R (fun _ => 0) w = 0 := by
  change 1 / p.T * ∫ τ in (0 : ℝ)..p.T,
    (P {ω | sigmaW p (R ω) τ * 0 + sigmaY p (R ω) τ * 0 ≤ w}).toReal = 0
  simp only [mul_zero, add_zero, not_le.2 hw, Set.ofPred_false, measure_empty, ENNReal.toReal_zero,
    intervalIntegral.integral_zero]

-- The constant unit dynasty below, under Dirac mass and with `r = ρ`, is an i.i.d. case.
example :
    (wealthRecursion logParams Unit).IsIIDCase (Measure.dirac ()) (fun _ => 1) (fun _ _ => 1)
      (fun _ _ => 1) := by
  refine ⟨measurable_const, fun _ => ⟨measurable_const, measurable_const⟩, ?_,
    fun _ => IdentDistrib.refl measurable_const.aemeasurable, fun _ _ => le_rfl⟩
  rw [iIndep_iff]
  intro s f _
  simp only [Measure.dirac_apply]
  by_cases h : ∀ i ∈ s, () ∈ f i
  · rw [Set.indicator_of_mem (Set.mem_iInter₂.2 h),
      Finset.prod_eq_one fun i hi => Set.indicator_of_mem (h i hi) _]
    rfl
  · obtain ⟨i, hi, hni⟩ : ∃ i ∈ s, () ∉ f i := by simpa using h
    rw [Set.indicator_of_notMem (fun hm => hni (Set.mem_iInter₂.1 hm i hi)),
      Finset.prod_eq_zero hi (Set.indicator_of_notMem hni _)]

-- With `T = ρ = χ = 1` and no estate tax, the return `r = 1` has `α = 1`, so every `μ` solves
-- `𝔼[α^μ] = 1` and there is no tail exponent.
example (P : Measure Ω) [IsProbabilityMeasure P] (μ : ℝ) :
    ¬ (wealthRecursion unitParams Ω).IsTailExponent P (fun _ => 1) μ := by
  have hα : alpha unitParams 1 = 1 := by
    simp only [alpha, effA, unitParams, sub_self, zero_div, sub_zero, one_mul]
    rw [integral_exp]
    norm_num
  rintro ⟨hμ, -, huniq⟩
  have h : ∫ _ω, alpha unitParams 1 ^ (μ + 1) ∂P = 1 := by simp [hα]
  have := huniq (μ + 1) (by linarith) h
  linarith

-- Two-point returns with `α = 4/5` and `α = 5/4`, of weights `5/9` and `4/9`, have tail exponent
-- `1`: `𝔼[α^μ] = (5/9) (5/4)^{-μ} + (4/9) (5/4)^μ = 1` only for `(5/4)^μ ∈ {1, 5/4}`.
private noncomputable def twoPoint : Measure Bool :=
  (5 / 9 : ENNReal) • Measure.dirac false + (4 / 9 : ENNReal) • Measure.dirac true

-- The return with `α = a`, for `a > 0`.
private noncomputable def returnOf (a : ℝ) : ℝ := log (a * (exp 1 + 1))

private theorem alpha_returnOf {a : ℝ} (ha : 0 < a) : alpha logParams (returnOf a) = a := by
  rw [alpha_log, returnOf, exp_log (by positivity)]
  have : 0 < exp 1 + 1 := by positivity
  field_simp

private theorem integral_twoPoint (f : Bool → ℝ) :
    ∫ ω, f ω ∂twoPoint = 5 / 9 * f false + 4 / 9 * f true := by
  have hi : ∀ ν : Measure Bool, IsFiniteMeasure ν → Integrable f ν := fun ν _ =>
    Integrable.of_finite
  have h1 : IsFiniteMeasure ((5 / 9 : ENNReal) • Measure.dirac false) :=
    ⟨by simpa using ENNReal.div_lt_top (by norm_num) (by norm_num)⟩
  have h2 : IsFiniteMeasure ((4 / 9 : ENNReal) • Measure.dirac true) :=
    ⟨by simpa using ENNReal.div_lt_top (by norm_num) (by norm_num)⟩
  rw [twoPoint, integral_add_measure (hi _ h1) (hi _ h2), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp only [smul_eq_mul]
  norm_num [ENNReal.toReal_div]

example : (wealthRecursion logParams Bool).IsTailExponent twoPoint
    (fun ω => if ω then returnOf (5 / 4) else returnOf (4 / 5)) 1 := by
  change 0 < (1 : ℝ) ∧ ∫ ω, alpha logParams (if ω then returnOf (5 / 4) else returnOf (4 / 5)) ^
      (1 : ℝ) ∂twoPoint = 1 ∧ ∀ μ', 0 < μ' → ∫ ω, alpha logParams
        (if ω then returnOf (5 / 4) else returnOf (4 / 5)) ^ μ' ∂twoPoint = 1 → μ' = 1
  have hhi := alpha_returnOf (show (0 : ℝ) < 5 / 4 by norm_num)
  have hlo := alpha_returnOf (show (0 : ℝ) < 4 / 5 by norm_num)
  refine ⟨one_pos, ?_, fun μ hμ h => ?_⟩
  · rw [integral_twoPoint]
    simp only [Bool.false_eq_true, ↓reduceIte, hhi, hlo, rpow_one]
    norm_num
  · rw [integral_twoPoint] at h
    simp only [Bool.false_eq_true, ↓reduceIte, hhi, hlo] at h
    -- with `x = (5/4)^μ > 1`: `(5/9)/x + (4/9) x = 1`, so `x = 5/4`
    set x := (5 / 4 : ℝ) ^ μ with hx
    have hx1 : 1 < x := one_lt_rpow (by norm_num) hμ
    have hlow : (4 / 5 : ℝ) ^ μ = x⁻¹ := by
      rw [hx, ← inv_rpow (by norm_num)]
      norm_num
    rw [hlow] at h
    have hx0 : x ≠ 0 := by positivity
    have hq : (x - 1) * (4 * x - 5) = 0 := by
      field_simp at h
      linarith
    have hx2 : x = 5 / 4 := by
      rcases mul_eq_zero.1 hq with h' | h'
      · linarith
      · linarith
    have : (5 / 4 : ℝ) ^ μ = (5 / 4 : ℝ) ^ (1 : ℝ) := by rw [← hx, hx2, rpow_one]
    have hl := congrArg (logb (5 / 4)) this
    rwa [logb_rpow (by norm_num) (by norm_num), logb_rpow (by norm_num) (by norm_num)] at hl

-- Relative risk aversion `σ = 2`: `A(r) = (r + ρ) / 2`.
private noncomputable def sqParams : Params where
  T := 1
  σ := 2
  ρ := 1
  χ := 1
  b := 0
  T_pos := one_pos
  one_le_σ := by norm_num
  ρ_pos := one_pos
  χ_pos := one_pos
  b_nonneg := le_rfl
  b_lt_one := one_pos

private theorem exp_half_sq : exp (1 / 2) * exp (1 / 2) = exp 1 := by
  rw [← exp_add]; norm_num

-- With `σ = 2`, `A(3) = (3 + 1) / 2 = 2`.
example : (wealthRecursion sqParams Ω).A 3 = 2 := by
  change effA sqParams 3 = 2
  simp only [effA, sqParams]
  norm_num

-- `β(2, y) = y (e² - 1) / (2 (e + 1))`: lifetime earnings carry the factor `(1 - e^{-rT}) / r`.
example (y : ℝ) :
    (wealthRecursion logParams Ω).β 2 y = y * (exp 2 - 1) / (2 * (exp 1 + 1)) := by
  change beta logParams 2 y = _
  simp only [beta, denom_log, effA_log, bequestB_log]
  simp only [logParams, mul_one, exp_neg]
  have h : 0 < exp 1 + 1 := by positivity
  have h2 : exp 2 ≠ 0 := (exp_pos 2).ne'
  field_simp
  ring

-- Mid-life coefficients: `σ_w(1, 1/2) = (e + √e) / (e + 1)` and
-- `σ_y(1, 1/2) = 2 (√e - 1) / (e + 1)`.
example : (wealthRecursion logParams Ω).σw 1 (1 / 2) =
    (exp 1 + exp (1 / 2)) / (exp 1 + 1) := by
  change sigmaW logParams 1 (1 / 2) = _
  simp only [sigmaW, denom_log, effA_log, bequestB_log]
  simp only [logParams]
  have h : 0 < exp 1 + 1 := by positivity
  rw [← exp_half_sq]
  field_simp
  norm_num
  ring

example : (wealthRecursion logParams Ω).σy 1 (1 / 2) = 2 * (exp (1 / 2) - 1) / (exp 1 + 1) := by
  change sigmaY logParams 1 (1 / 2) = _
  simp only [sigmaY, denom_log, effA_log, bequestB_log]
  simp only [logParams, one_mul, div_one, exp_neg]
  norm_num
  rw [show exp 1 = exp (1 / 2) ^ 2 by rw [sq, exp_half_sq]]
  have hs1 : 1 < exp (1 / 2) := one_lt_exp_iff.mpr (by norm_num)
  generalize exp (1 / 2) = s at hs1 ⊢
  have h0 : s ≠ 0 := by positivity
  have h1 : s ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : s ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

end DomainsTest.Economics.IntergenerationalWealth
