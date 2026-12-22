/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.DeterministicGap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Payment-free optimum for the two-type gap instance

On the two-type, three-outcome table `DeterministicGap.table` under its uniform prior, every
truthful payment-free deterministic rule has value at most `1/2`
(`DeterministicGap.objective_le_half`, with the same optimum from the exact search,
`DeterministicGap.optPaymentFree_table`). Offering `B` to the low type and `(A + C) / 2` to the
high type, without charges, achieves `3/4` (`DeterministicGap.lottery_objective`), strictly more
than every feasible binary payment-free rule (`DeterministicGap.strict_gap`). This module
establishes the exact optimum over all truthful, payment-free real lottery rules on this table and
prior: `5/6`, so the `3/4` lottery improves strictly on payment-free deterministic rules but is not
optimal. Rules with charges are not covered; a deterministic rule with charges reaches `1` (see
the mirrored tests).

Offering `B` to the low type and `(2/3) A + (1/3) C` to the high type is payment-free,
dominant-strategy incentive compatible, and individually rational against the zero outside option,
with objective `5/6` (`optimalLottery_feasible`, `optimalLottery_objective`). Conversely, writing
`(a, b, c)` and `(a', b', c')` for the high- and low-type lotteries of any payment-free
dominant-strategy incentive compatible real rule, the low type's incentive constraint
`3 a + 2 b ≤ 3 a' + 2 b'` together with simplex nonnegativity and normalization yields
`a + b' = (1/3)(3 a + 2 b - 3 a' - 2 b') + a' + (5/3) b' - (2/3) b ≤ 5/3`, so the objective
`(a + b') / 2` is at most `5/6` (`objective_le_five_sixths`, `optimalLottery_isOptimal`). Because
all valuations in `table` are nonnegative, every payment-free rule automatically satisfies
participation against the zero outside option (`participatesAt_table_of_paymentFree`), so the
payment-free optimum is `5/6` with or without that participation constraint.

## References

* V. Conitzer and T. Sandholm, *Automated mechanism design: complexity results stemming from the
  single-agent setting*, ICEC 2003, §§2–3, Definitions 1–5.
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.DeterministicGap

open Convexity Finset MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis

/-- Offer `B` to the low type and `(2/3) A + (1/3) C` to the high type, with zero charges. -/
def optimalLottery : Rule Types (Fin 3) := fun r ↦
  (if r () = 0 then .single 1 else
    .duple 0 2 (s := 2 / 3) (t := 1 / 3) (by norm_num) (by norm_num) (by norm_num), 0)

/-- All valuations in `table` are nonnegative, so every payment-free rule automatically satisfies
participation against the zero outside option. -/
theorem participatesAt_table_of_paymentFree {f : Rule Types (Fin 3)} (hpf : IsPaymentFree f) :
    ParticipatesAt table.valueR table.outsideR f := by
  intro i r
  cases i
  rw [eq_prof r]
  generalize r () = x
  have hv : ∀ o : Fin 3, 0 ≤ table.valueR () x o := by
    intro o
    fin_cases x <;> fin_cases o <;> simp [RationalTable.valueR, table]
  change ((0 : ℚ) : ℝ) ≤ (∑ o : Fin 3, (f (prof x)).1.weights o * table.valueR () x o) -
    (f (prof x)).2 ()
  rw [Rat.cast_zero, hpf (prof x) (), sub_zero]
  exact Finset.sum_nonneg fun o _ ↦ mul_nonneg ((f (prof x)).1.weights_nonneg o) (hv o)

/-- The `5/6` lottery rule is payment-free and feasible (respecting allowed outcomes,
dominant-strategy incentive compatible, and participating against the zero outside option). -/
theorem optimalLottery_feasible :
    IsPaymentFree optimalLottery ∧
      Feasible table.allowR table.valueR table.outsideR optimalLottery := by
  refine ⟨fun _ _ ↦ rfl, fun r o ho ↦ absurd rfl ho, ?_,
    participatesAt_table_of_paymentFree fun _ _ ↦ rfl⟩
  intro i r s
  rw [eq_prof r, Function.update_eq_const_of_subsingleton,
    eq_prof (Function.const Unit s), Function.const_apply]
  generalize r () = x
  fin_cases x <;> fin_cases s <;>
    simp [payoff, optimalLottery, prof, Fin.sum_univ_three, Finsupp.single_apply,
      RationalTable.valueR, table]

/-- The `5/6` lottery rule attains objective `5/6` for arbitrary transfer weights. -/
theorem optimalLottery_objective (w : Reports Types → Unit → ℝ) :
    objective prior table.scoreR w optimalLottery = 5 / 6 := by
  rw [objective, sum_profile]
  simp [prior_weights, optimalLottery, prof, Fin.sum_univ_three, Finsupp.single_apply,
    RationalTable.scoreR, table]
  norm_num

/-- **Payment-free upper bound.** Every payment-free, dominant-strategy incentive compatible real
lottery rule on `table` has objective at most `5/6` under its uniform prior, for arbitrary
transfer weights `w`. -/
theorem objective_le_five_sixths {f : Rule Types (Fin 3)} (hpf : IsPaymentFree f)
    (hdsic : IsDominantStrategyIncentiveCompatible (payoff table.valueR) f)
    (w : Reports Types → Unit → ℝ) :
    objective prior table.scoreR w f ≤ 5 / 6 := by
  have hL := hdsic () (prof 0) 1
  rw [Function.update_eq_const_of_subsingleton, eq_prof (Function.const Unit 1),
    Function.const_apply] at hL
  have hchargeL : (f (prof 0)).2 () = 0 := hpf (prof 0) ()
  have hchargeH : (f (prof 1)).2 () = 0 := hpf (prof 1) ()
  simp only [payoff, Fin.sum_univ_three, RationalTable.valueR, table, prof, hchargeL, hchargeH,
    sub_zero] at hL
  have hL' :
      (f (prof 1)).1.weights 0 * 3 + (f (prof 1)).1.weights 1 * 2 ≤
        (f (prof 0)).1.weights 0 * 3 + (f (prof 0)).1.weights 1 * 2 := by
    simpa using hL
  have hsumL := (f (prof 0)).1.total_of_fintype
  rw [Fin.sum_univ_three] at hsumL
  have ha'0 : 0 ≤ (f (prof 0)).1.weights 0 := (f (prof 0)).1.weights_nonneg 0
  have hc'0 : 0 ≤ (f (prof 0)).1.weights 2 := (f (prof 0)).1.weights_nonneg 2
  have hb0 : 0 ≤ (f (prof 1)).1.weights 1 := (f (prof 1)).1.weights_nonneg 1
  have hobj :
      objective prior table.scoreR w f =
        ((f (prof 1)).1.weights 0 + (f (prof 0)).1.weights 1) / 2 := by
    rw [objective, sum_profile]
    simp only [prior_weights, Fin.sum_univ_three, Fintype.sum_unique, RationalTable.scoreR, table,
      prof, hchargeL, hchargeH, mul_zero, add_zero]
    norm_num
    ring
  rw [hobj]
  linarith

/-- **Payment-free optimum.** On `table` under its uniform prior, `optimalLottery` is
payment-free and feasible, attains objective `5/6`, and maximizes the objective over all feasible
payment-free real lottery rules, both with the zero outside option and with no participation
constraint. -/
theorem optimalLottery_isOptimal (w : Reports Types → Unit → ℝ) :
    IsPaymentFree optimalLottery ∧
      Feasible table.allowR table.valueR table.outsideR optimalLottery ∧
      objective prior table.scoreR w optimalLottery = 5 / 6 ∧
      (∀ f, IsPaymentFree f → Feasible table.allowR table.valueR table.outsideR f →
        objective prior table.scoreR w f ≤ objective prior table.scoreR w optimalLottery) ∧
      (∀ f, IsPaymentFree f → Feasible table.allowR table.valueR none f →
        objective prior table.scoreR w f ≤ objective prior table.scoreR w optimalLottery) := by
  refine ⟨optimalLottery_feasible.1, optimalLottery_feasible.2, optimalLottery_objective w, ?_, ?_⟩
  · intro f hpf hf
    rw [optimalLottery_objective]
    exact objective_le_five_sixths hpf hf.2.1 w
  · intro f hpf hf
    rw [optimalLottery_objective]
    exact objective_le_five_sixths hpf hf.2.1 w

/-- Among payment-free rules, the `3/4` lottery of `DeterministicGap` is strictly suboptimal
relative to `optimalLottery`. -/
theorem lottery_lt_optimalLottery (w : Reports Types → Unit → ℝ) :
    objective prior table.scoreR w lottery < objective prior table.scoreR w optimalLottery := by
  rw [lottery_objective, optimalLottery_objective]
  norm_num

end MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.DeterministicGap
