/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Actuarial.MultipleInsurers
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Tests for Pareto optimal insurance with several insurers

The expectation is a risk evaluation on $L^1(P)$. In the market where every agent evaluates risks
by their expectation and the loss is the constant $1$, every admissible contract has the same sum
of evaluations, so the contract in which the policyholder keeps the whole loss and pays no premium
is feasible, minimizes that sum and is therefore Pareto optimal.
-/

namespace DomainsTest.Economics.Actuarial.MultipleInsurers

open MeasureTheory Domains.Economics.Actuarial.MultipleInsurers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

-- The expectation of an integrable risk is the value of the `L¹` integral, a linear map.
omit [IsProbabilityMeasure P] in
theorem integral_eq_integralCLM (Y : Lp ℝ 1 P) : ∫ ω, Y ω ∂P = L1.integralCLM Y :=
  (L1.integral_eq_integral Y).symm.trans (L1.integral_eq Y)

-- The expectation of a constant risk is that constant.
theorem integralCLM_const (m : ℝ) : L1.integralCLM (Lp.const 1 P m) = m := by
  rw [← integral_eq_integralCLM, integral_congr_ae (Lp.coeFn_const 1 P m)]
  simp

-- The expectation is a risk evaluation.
theorem isRiskEvaluation_integral :
    IsRiskEvaluation P 1 fun Y : Lp ℝ 1 P => ∫ ω, Y ω ∂P := by
  refine isRiskEvaluation_iff.2 ⟨fun Y Z h => ?_, ?_, fun Y m => ?_⟩
  · have hY : ∫ x, x ∂(P.map Y) = ∫ ω, Y ω ∂P :=
      integral_map (Lp.aestronglyMeasurable Y).aemeasurable aestronglyMeasurable_id
    have hZ : ∫ x, x ∂(P.map Z) = ∫ ω, Z ω ∂P :=
      integral_map (Lp.aestronglyMeasurable Z).aemeasurable aestronglyMeasurable_id
    rw [← hY, ← hZ, h]
  · simp only [integral_eq_integralCLM, map_zero]
  · simp only [integral_eq_integralCLM, map_add, integralCLM_const]

-- The market where every agent evaluates risks by their expectation and the loss is `1`.
noncomputable def expectationMarket (ι : Type*) : InsuranceMarket P 1 ι where
  loss := Lp.const 1 P (1 : ℝ)
  loss_nonneg := (Lp.coeFn_nonneg _).1 <| (Lp.coeFn_const 1 P (1 : ℝ)).mono fun _ _ => by simp
  insurerRisk _ := fun Y => ∫ ω, Y ω ∂P
  holderRisk := fun Y => ∫ ω, Y ω ∂P
  isRiskEvaluation_insurerRisk _ := isRiskEvaluation_integral
  isRiskEvaluation_holderRisk := isRiskEvaluation_integral

-- The contract in which the policyholder keeps the whole loss and pays no premium.
noncomputable def keepAll (ι : Type*) : Contract P 1 ι where
  premium _ := 0
  insurerShare _ := 0
  holderShare := Lp.const 1 P (1 : ℝ)

variable {ι : Type*} [Fintype ι]

-- In the expectation market every admissible contract has the sum of evaluations `1`.
theorem riskSum_expectationMarket {c : Contract P 1 ι}
    (hc : (expectationMarket (P := P) ι).IsContract c) :
    (expectationMarket ι).riskSum c = 1 := by
  obtain ⟨-, -, -, hsum⟩ := InsuranceMarket.isContract_iff.1 hc
  rw [InsuranceMarket.riskSum_eq]
  change ∑ i, ∫ ω, c.insurerShare i ω ∂P + ∫ ω, c.holderShare ω ∂P = 1
  simp only [integral_eq_integralCLM]
  rw [← map_sum, ← map_add, hsum]
  exact integralCLM_const 1

-- Keeping the whole loss without premiums is feasible.
theorem isFeasible_keepAll : (expectationMarket (P := P) ι).IsFeasible (keepAll ι) := by
  refine InsuranceMarket.isFeasible_iff.2 ⟨InsuranceMarket.isContract_iff.2
    ⟨fun _ => le_rfl, fun _ => le_rfl, (expectationMarket ι).loss_nonneg, by simp [keepAll,
      expectationMarket]⟩, fun i => ?_, ?_⟩
  · rw [InsuranceMarket.insurerValue_eq]
    simp [expectationMarket, keepAll, integral_eq_integralCLM]
  · rw [InsuranceMarket.holderValue_eq]
    simp [expectationMarket, keepAll]

-- Keeping the whole loss without premiums is Pareto optimal in the expectation market.
theorem isParetoOptimal_keepAll : (expectationMarket (P := P) ι).IsParetoOptimal (keepAll ι) :=
  InsuranceMarket.isParetoOptimal_of_isFeasible_of_riskSum_le _ isFeasible_keepAll fun c' hc' => by
    rw [riskSum_expectationMarket (InsuranceMarket.isFeasible_iff.1 isFeasible_keepAll).1,
      riskSum_expectationMarket (InsuranceMarket.isFeasible_iff.1 hc').1]

end DomainsTest.Economics.Actuarial.MultipleInsurers
