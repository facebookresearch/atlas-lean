/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Finance.RegimeSwitchingCashFlows
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.StickyKernel
import Mathlib.Tactic.NormNum

/-!
# Tests for the regime-switching cash-flow model

A model with the source's parameter restrictions; the generator and the transition function of
the aggregate shock, which is the two-state chain with sticky transition kernel; the exit-time law
at concrete rates, including an absorbing regime; the shocks exist, and with them the abandonment
value of a model with drift below the riskless rate is a finite expectation; the idiosyncratic
shock without volatility; the abandonment and liquidation values at `x = 0` and for `α = 1`; and
the debt structure at concrete values, with the retirement density against `exponentialPDFReal`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Matrix
open scoped NNReal ENNReal

namespace DomainsTest.Economics.Finance.RegimeSwitchingCashFlows

open Domains.Economics.Finance.RegimeSwitchingCashFlows

/-- A model with the source's restrictions: `μ < r`, `σ > 0`, `y_H > y_L > 0`, positive exit
rates and recovery rates in `(0, 1)`. -/
noncomputable def exampleModel : Model where
  r := 1 / 20
  μ := 1 / 100
  σ := 1 / 4
  τ := 7 / 20
  y := ![1, 2]
  rate := ![1 / 2, 1 / 4]
  α := ![1 / 2, 3 / 5]

example : exampleModel.μ < exampleModel.r ∧ 0 < exampleModel.σ ∧ 0 < exampleModel.y 0 ∧
    exampleModel.y 0 < exampleModel.y 1 ∧ (∀ i, 0 < exampleModel.rate i) ∧
    ∀ i, exampleModel.α i ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨by norm_num [exampleModel], by norm_num [exampleModel], by norm_num [exampleModel],
    by norm_num [exampleModel], fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    fin_cases i <;> norm_num [exampleModel]

lemma exampleModel_rate_nonneg : ∀ i, 0 ≤ exampleModel.rate i := by
  intro i
  fin_cases i <;> norm_num [exampleModel]

/-! ### The aggregate shock -/

example : regimeGenerator ![2, 3] = !![-2, 2; 3, -3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [regimeGenerator]

lemma rate_one_nonneg : ∀ i : Fin 2, 0 ≤ (![1, 1] : Fin 2 → ℝ) i := by
  intro i
  fin_cases i <;> norm_num

/-- With both exit rates `1`, the chain started in regime `0` is in regime `0` at time `t` with
probability `(1 + e^{-2t}) / 2`. -/
example (t : ℝ≥0) :
    (ctmcInputMeasure (isRateMatrix_regimeGenerator rate_one_nonneg)).real
        {s | ctmcPath (regimeGenerator ![1, 1]) 0 s t = 0} = (1 + Real.exp (-(2 * t))) / 2 := by
  rw [IsRateMatrix.ctmcInputMeasure_real_ctmcPath_eq]
  have hQ : regimeGenerator ![1, 1] = !![-1, 1; 1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [regimeGenerator]
  rw [hQ, ctmcTransition_twoStateRate (by norm_num), stickyKernel_apply]
  norm_num
  ring

/-- The exit time from regime `1` at rates `(2, 3)` exceeds `1` with probability `e^{-3}`. -/
example (h : ∀ i, 0 ≤ (![2, 3] : Fin 2 → ℝ) i) :
    (ctmcInputMeasure (isRateMatrix_regimeGenerator h)).real
        {s | ENNReal.ofReal 1 < exitTime ![2, 3] 1 s} = Real.exp (-3) := by
  rw [ctmcInputMeasure_real_lt_exitTime h 1 zero_le_one]
  norm_num

/-- A regime with exit rate `0` is absorbing: the chain never leaves it. -/
example (s : ℕ → (Fin 2 → Fin 2) × ℝ) : exitTime ![0, 1] 0 s = ∞ := by
  simp [exitTime_eq]

/-! ### The shocks exist, and the abandonment value is a finite expectation -/

example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (ξ : Ω → ℕ → (Fin 2 → Fin 2) × ℝ), IsShocks P W ξ exampleModel.rate ∧
      ∀ i x, Integrable (fun ω ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-(exampleModel.r * t)) *
        ((1 - exampleModel.τ) * exampleModel.operatingProfit W ξ i x t.toNNReal ω)) P := by
  obtain ⟨Ω, _, P, W, ξ, hS, hm, hc, -⟩ := exists_isShocks exampleModel_rate_nonneg
  exact ⟨Ω, _, P, W, ξ, hS, fun i x ↦ exampleModel.integrable_integral_discountedProfit hS
    (measurable_uncurry_of_continuous_of_measurable hc hm) (by norm_num [exampleModel]) i x⟩

/-- On the shocks of the example model, the idiosyncratic shock has mean `x e^{t / 100}`, the
aggregate shock starts at `y_i` almost surely, and the low regime is left after time `2` with
probability `e^{-1}`. -/
example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (ξ : Ω → ℕ → (Fin 2 → Fin 2) × ℝ), IsShocks P W ξ exampleModel.rate ∧
      (∀ x t, ∫ ω, exampleModel.idiosyncraticShock W x t ω ∂P = x * Real.exp (t / 100)) ∧
      (∀ i, ∀ᵐ ω ∂P, exampleModel.aggregateShock ξ i 0 ω = exampleModel.y i) ∧
      P.real {ω | ENNReal.ofReal 2 < exitTime exampleModel.rate 0 (ξ ω)} = Real.exp (-1) := by
  obtain ⟨Ω, _, P, W, ξ, hS, -, -, -⟩ := exists_isShocks exampleModel_rate_nonneg
  refine ⟨Ω, _, P, W, ξ, hS, fun x t ↦ ?_, fun i ↦ exampleModel.ae_aggregateShock_zero hS i, ?_⟩
  · rw [exampleModel.integral_idiosyncraticShock hS.isBrownianReal.toIsPreBrownianReal]
    norm_num [exampleModel, div_eq_inv_mul, mul_comm]
  · rw [hS.measureReal_lt_exitTime 0 (by norm_num)]
    norm_num [exampleModel]

/-! ### The idiosyncratic shock, the abandonment value and the liquidation value -/

/-- Without volatility the idiosyncratic shock is the deterministic path `x e^{μ t}`. -/
example {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    ({ exampleModel with σ := 0 } : Model).idiosyncraticShock W x t ω =
      x * Real.exp (exampleModel.μ * t) := by
  simp [Model.idiosyncraticShock]

example {Ω : Type*} {_ : MeasurableSpace Ω} (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (ξ : Ω → ℕ → (Fin 2 → Fin 2) × ℝ) (i : Fin 2) :
    exampleModel.abandonmentValue P W ξ i 0 = 0 := by
  simpa using exampleModel.abandonmentValue_mul P W ξ i 0 1

example {Ω : Type*} {_ : MeasurableSpace Ω} (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (ξ : Ω → ℕ → (Fin 2 → Fin 2) × ℝ) (i : Fin 2) (x : ℝ) :
    ({ exampleModel with α := fun _ ↦ 1 } : Model).liquidationValue P W ξ i x =
      exampleModel.abandonmentValue P W ξ i x := by
  simp [Model.liquidationValue, Model.abandonmentValue, Model.operatingProfit,
    Model.idiosyncraticShock, Model.aggregateShock, exampleModel]

/-! ### Finite-maturity debt -/

/-- Coupon `5`, retirement rate `4` and principal `100`. -/
noncomputable def exampleDebt : Debt where
  coupon := 5
  retirementRate := 4
  principal := 100

example : ∫ t in Ioi (0 : ℝ), t * exampleDebt.retirementDensity t = 1 / 4 := by
  rw [exampleDebt.integral_mul_retirementDensity (by norm_num [exampleDebt])]
  norm_num [exampleDebt]

example : ∫ t in Ioi (0 : ℝ), exampleDebt.retirementDensity t = 1 :=
  exampleDebt.integral_retirementDensity (by norm_num [exampleDebt])

/-- For `t ≥ 0` the retirement density equals Mathlib's `exponentialPDFReal` with rate `m`, here
`4`; for `t < 0` the formula `m e^{-mt}` is kept, where `exponentialPDFReal` is `0`. -/
example : exampleDebt.retirementDensity 1 = exponentialPDFReal 4 1 ∧
    exampleDebt.retirementDensity (-1) = 4 * Real.exp 4 ∧ exponentialPDFReal 4 (-1) = 0 := by
  refine ⟨exampleDebt.retirementDensity_eq_exponentialPDFReal zero_le_one, ?_, ?_⟩
  · norm_num [Debt.retirementDensity, exampleDebt]
  · simp [exponentialPDFReal, gammaPDFReal]

example : exampleDebt.outstandingFraction 1 = Real.exp (-4) := by
  norm_num [Debt.outstandingFraction, exampleDebt]

example (t : ℝ) :
    100 * exampleDebt.outstandingFraction t +
      ∫ s in (0 : ℝ)..t, 4 * 100 * exampleDebt.outstandingFraction (t - s) = 100 :=
  exampleDebt.principal_mul_outstandingFraction_add_integral t

/-- A fraction that starts at `1` and decreases at the rate `4` is `e^{-4t}`. -/
example (F : ℝ → ℝ) (h0 : F 0 = 1) (hF : ∀ t, HasDerivAt F (-(4 * F t)) t) :
    F 2 = Real.exp (-8) := by
  rw [exampleDebt.eq_outstandingFraction h0 hF 2]
  norm_num [Debt.outstandingFraction, exampleDebt]

end DomainsTest.Economics.Finance.RegimeSwitchingCashFlows
