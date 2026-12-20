/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.DeterministicGapOptimum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the payment-free optimum

Covers the `5/6` attainer and bound under the uniform prior, an irrational real competitor
strictly between `3/4` and `5/6`, tightness of the low type's incentive constraint, and negative
controls dropping either incentive compatibility or payment-freedom (each reaches `1`).
-/

open Convexity MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis
open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.DeterministicGap

namespace MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesis.DeterministicGapOptimum

/-! ### Spike on an irrational real lottery strictly between `3/4` and `5/6` -/

private lemma inv_sqrt_three_nonneg : (0 : ℝ) ≤ (Real.sqrt 3)⁻¹ :=
  inv_nonneg.2 (Real.sqrt_nonneg 3)

private lemma inv_sqrt_three_le_one : (Real.sqrt 3)⁻¹ ≤ 1 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact inv_le_one_of_one_le₀ h1

private lemma sqrt_three_le_two : Real.sqrt 3 ≤ 2 :=
  Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

private lemma half_lt_inv_sqrt_three : (1 / 2 : ℝ) < (Real.sqrt 3)⁻¹ := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hlt : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [one_div, inv_lt_inv₀ (by norm_num) hpos]
  exact hlt

private lemma inv_sqrt_three_lt_two_thirds : (Real.sqrt 3)⁻¹ < (2 / 3 : ℝ) := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hlt : (3 / 2 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, inv_lt_inv₀ hpos (by norm_num)]
  exact hlt

/-- Real irrational competitor: offer `B` to the low type and `(1/√3) A + (1 - 1/√3) C` to the
high type, with zero charges. -/
private noncomputable def irrationalLottery : Rule Types (Fin 3) := fun r ↦
  (if r () = 0 then .single 1 else
    .duple 0 2 (s := (Real.sqrt 3)⁻¹) (t := 1 - (Real.sqrt 3)⁻¹)
      inv_sqrt_three_nonneg (sub_nonneg.2 inv_sqrt_three_le_one) (by ring), 0)

private lemma irrationalLottery_feasible :
    IsPaymentFree irrationalLottery ∧
      Feasible table.allowR table.valueR table.outsideR irrationalLottery := by
  refine ⟨fun _ _ ↦ rfl, fun r o ho ↦ absurd rfl ho, ?_,
    participatesAt_table_of_paymentFree fun _ _ ↦ rfl⟩
  have hmul : (Real.sqrt 3)⁻¹ * 3 = Real.sqrt 3 := by
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    calc (Real.sqrt 3)⁻¹ * 3 = (Real.sqrt 3)⁻¹ * (Real.sqrt 3 * Real.sqrt 3) := by rw [hsq]
      _ = Real.sqrt 3 := inv_mul_cancel_left₀ hne _
  have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  intro i r s
  rw [eq_prof r, Function.update_eq_const_of_subsingleton,
    eq_prof (Function.const Unit s), Function.const_apply]
  generalize r () = x
  fin_cases x <;> fin_cases s
  · simp [payoff, irrationalLottery, prof, Finsupp.single_apply, RationalTable.valueR, table]
  · simpa [payoff, irrationalLottery, prof, Fin.sum_univ_three, Finsupp.single_apply,
      RationalTable.valueR, table, hmul] using sqrt_three_le_two
  · simp [payoff, irrationalLottery, prof, Fin.sum_univ_three, Finsupp.single_apply,
      RationalTable.valueR, table, hmul, h1]
  · simp [payoff, irrationalLottery, prof, Finsupp.single_apply, RationalTable.valueR, table]

/-- The irrational lottery is feasible, beats the `3/4` lottery, and is strictly below the proved
global optimum `5/6`. -/
example (w : Reports Types → Unit → ℝ) :
    3 / 4 < objective prior table.scoreR w irrationalLottery ∧
      objective prior table.scoreR w irrationalLottery < 5 / 6 ∧
      objective prior table.scoreR w irrationalLottery ≤
        objective prior table.scoreR w optimalLottery := by
  have hval : objective prior table.scoreR w irrationalLottery = (1 + (Real.sqrt 3)⁻¹) / 2 := by
    rw [objective, sum_profile]
    simp [prior_weights, irrationalLottery, prof, Fin.sum_univ_three, Finsupp.single_apply,
      RationalTable.scoreR, table]
    ring
  refine ⟨?_, ?_, (optimalLottery_isOptimal w).2.2.2.1 irrationalLottery
      irrationalLottery_feasible.1 irrationalLottery_feasible.2⟩
  · rw [hval]
    linarith [half_lt_inv_sqrt_three]
  · rw [hval]
    linarith [inv_sqrt_three_lt_two_thirds]

/-! ### Negative controls: both DSIC and payment-freedom are load-bearing -/

/-- Negative control 1 (drop DSIC): assigning `B` to low and `A` to high with zero charges is
payment-free and individually rational with value `1 > 5/6`, so it must fail DSIC. -/
private noncomputable def nonDSICRule : Rule Types (Fin 3) :=
  diracRule (fun r ↦ if r () = 0 then 1 else 0) 0

example :
    IsPaymentFree nonDSICRule ∧
      Respects table.allowR nonDSICRule ∧
      ParticipatesAt table.valueR table.outsideR nonDSICRule ∧
      objective prior table.scoreR 0 nonDSICRule = 1 ∧
      ¬ IsDominantStrategyIncentiveCompatible (payoff table.valueR) nonDSICRule := by
  have hobj : objective prior table.scoreR 0 nonDSICRule = 1 := by
    rw [nonDSICRule, objective_diracRule_zero, sum_profile]
    simp [prior_weights, RationalTable.scoreR, table, prof]
    norm_num
  refine ⟨fun _ _ ↦ rfl, fun r o ho ↦ absurd rfl ho,
    participatesAt_table_of_paymentFree fun _ _ ↦ rfl, hobj, ?_⟩
  intro hdsic
  have hle := objective_le_five_sixths (fun _ _ ↦ rfl) hdsic 0
  linarith

/-- Negative control 2 (drop `IsPaymentFree`): allowing charges while keeping DSIC, IR and
deterministic outcomes achieves `1 > 5/6`, so the `1/2`, `3/4` and `5/6` values all concern
payment-free rules. -/
private noncomputable def chargedRule : Rule Types (Fin 3) :=
  diracRule (fun r ↦ if r () = 0 then 1 else 0) (fun r _ ↦ if r () = 0 then 0 else 2)

example :
    Feasible table.allowR table.valueR table.outsideR chargedRule ∧
      objective prior table.scoreR 0 chargedRule = 1 ∧
      ¬ IsPaymentFree chargedRule := by
  refine ⟨⟨fun r o ho ↦ absurd rfl ho, ?_, ?_⟩, ?_, ?_⟩
  · intro i r s
    rw [eq_prof r, Function.update_eq_const_of_subsingleton,
    eq_prof (Function.const Unit s), Function.const_apply]
    generalize r () = x
    fin_cases x <;> fin_cases s <;>
      simp [chargedRule, prof, RationalTable.valueR, table] <;> norm_num
  · intro i r
    rw [eq_prof r]
    generalize r () = x
    fin_cases x <;> simp [chargedRule, prof, RationalTable.valueR, table]
    norm_num
  · rw [chargedRule, objective_diracRule, sum_profile]
    simp [prior_weights, RationalTable.scoreR, table, prof]
    norm_num
  · intro hpf
    have h := hpf (prof 1) ()
    simp [chargedRule, diracRule, prof] at h

/-! ### Non-binarity, strict improvement over `lottery`, and binding low-type IC -/

example : ¬ IsBinary optimalLottery := fun h ↦ by
  rcases h (prof 1) 0 with h0 | h0
  · simp [optimalLottery, prof] at h0
  · simp [optimalLottery, prof] at h0
    norm_num at h0

example : objective prior table.scoreR 0 lottery < objective prior table.scoreR 0 optimalLottery :=
  lottery_lt_optimalLottery 0

example :
    payoff table.valueR () 0 (optimalLottery (prof 1)) =
      payoff table.valueR () 0 (optimalLottery (prof 0)) ∧
    payoff table.valueR () 1 (optimalLottery (prof 0)) <
      payoff table.valueR () 1 (optimalLottery (prof 1)) := by
  simp [payoff, optimalLottery, prof, Fin.sum_univ_three, Finsupp.single_apply,
    RationalTable.valueR, table]

end MathlibExtTest.GameTheory.MechanismDesign.FiniteSynthesis.DeterministicGapOptimum
