/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.Menus
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A strict gap between deterministic and randomized finite synthesis

One agent has two equally likely types, low (`0`) and high (`1`); outcomes are `0 = A`,
`1 = B`, `2 = C`. The low type values them `(3, 2, 0)` and the high type `(3, 1, 0)`. The designer
scores `1` exactly at (low, `B`) and (high, `A`). The gap compares payment-free rules (every
charge zero) and the stipulated outside option is `0`.

Both types rank the outcomes strictly and identically, so every dominant-strategy incentive
compatible payment-free outcome map is constant (`eq_of_isDSIC`) and has value at most `1/2`
under the uniform prior (`objective_le_half`), attained by the constant `B`. Offering `B` to the
low type and the even lottery over `A` and `C` to the high type, both without charge, is feasible
with value `3/4` (`lottery_feasible`, `lottery_objective`), strictly better than every feasible
binary payment-free rule (`strict_gap`). No claim is made that this lottery is optimal among all
rules, and rules with charges are not compared. The exact search reports the payment-free
deterministic optimum `1/2` under the uniform prior (`optPaymentFree_table`).

## Prior sensitivity, duplicate entries and ties

* `no_gap_at_point_prior`: with all prior mass on the low type, the constant `B` has value `1`
  and no payment-free rule, deterministic or not, does better, so the same table has no gap.
* `PostedPrice.prior_reverses_ranking`: a single buyer of value `1` or `3`; unlike the gap, these
  rules charge prices. The price-`3` sale earns more than the price-`1` sale when the high type
  has mass `1/2`, and less at mass `1/4`. This compares two fixed deterministic rules on one
  explicit table; it is not an optimality claim, and approximating a family of instances is a
  different question.
* `PostedPrice.card_menu_price1` (duplicate rows shrink the menu) and `PostedPrice.tie_choices`
  (a zero-utility tie: two valid choices whose revenues `3 q` and `0` differ unless the high type
  has mass `q = 0`).

## References

* V. Conitzer and T. Sandholm, *Automated mechanism design: complexity results stemming from the
  single-agent setting*, ICEC 2003, §§2–3, Definitions 1–5.
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.DeterministicGap

open Convexity Finset MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis

/-- One agent with two types: `0` low, `1` high. -/
abbrev Types (_ : Unit) := Fin 2

/-- The profile in which the agent has type `t`. -/
def prof (t : Fin 2) : Reports Types := fun _ ↦ t

theorem eq_prof (r : Reports Types) : r = prof (r ()) := rfl

theorem sum_profile {M : Type*} [AddCommMonoid M] (g : Reports Types → M) :
    ∑ r, g r = g (prof 0) + g (prof 1) := by
  rw [Fintype.sum_equiv (Equiv.funUnique Unit (Fin 2)) g (fun t ↦ g (prof t)) fun r ↦ rfl,
    Fin.sum_univ_two]

/-- The rational table of the example: one agent, low (`0`) and high (`1`) types with prior `1/2`
each, outcomes `A`, `B`, `C` (`0`, `1`, `2`), all allowed; utilities `(3, 2, 0)` for the low type
and `(3, 1, 0)` for the high type in `A, B, C` order; outside utility `0`; designer score `1` at
(low, `B`) and (high, `A`) and `0` elsewhere. -/
def table : RationalTable Types (Fin 3) where
  prior _ := 1 / 2
  allow _ _ := true
  value _ t o := ![![3, 2, 0], ![3, 1, 0]] t o
  outside := some fun _ _ ↦ 0
  score r o := if (r () = 0 ∧ o = 1) ∨ (r () = 1 ∧ o = 0) then 1 else 0

theorem prior_nonneg (r : Reports Types) : 0 ≤ table.prior r := by
  norm_num [table]

theorem prior_sum : ∑ r, table.prior r = 1 := by
  rw [sum_profile]
  norm_num [table]

/-- The uniform prior of `table`: mass `1/2` on each type. -/
def prior : StdSimplex ℝ (Reports Types) :=
  table.priorR prior_nonneg prior_sum

theorem prior_weights (r : Reports Types) : prior.weights r = table.prior r :=
  table.priorR_weights _ _ r

/-- Strict identical rankings on `table`: a truthful payment-free outcome map is constant. -/
theorem eq_of_isDSIC {a : Reports Types → Fin 3}
    (ha : IsDominantStrategyIncentiveCompatible table.valueR a) : a (prof 0) = a (prof 1) := by
  have hL := ha () (prof 0) 1
  have hH := ha () (prof 1) 0
  rw [Function.update_eq_const_of_subsingleton, eq_prof (Function.const Unit 1)] at hL
  rw [Function.update_eq_const_of_subsingleton, eq_prof (Function.const Unit 0)] at hH
  simp only [Function.const_apply] at hL hH
  generalize a (prof 0) = x at hL hH ⊢
  generalize a (prof 1) = y at hL hH ⊢
  simp only [RationalTable.valueR, table, prof] at hL hH
  revert hL hH
  fin_cases x <;> fin_cases y <;> norm_num

/-- On `table` under its uniform prior, every truthful payment-free outcome map has value at most
`1/2`, whatever the charge weights. -/
theorem objective_le_half {a : Reports Types → Fin 3}
    (ha : IsDominantStrategyIncentiveCompatible table.valueR a) (w : Reports Types → Unit → ℝ) :
    objective prior table.scoreR w (diracRule a 0) ≤ 1 / 2 := by
  rw [objective_diracRule_zero, sum_profile, ← eq_of_isDSIC ha]
  generalize a (prof 0) = x
  simp only [prior_weights, RationalTable.scoreR, table, prof]
  fin_cases x <;> norm_num

/-- On `table` under its uniform prior, the constant `B` without charges is feasible with value
`1/2`. -/
theorem const_feasible (w : Reports Types → Unit → ℝ) :
    Feasible table.allowR table.valueR table.outsideR (diracRule (fun _ ↦ 1) 0) ∧
      objective prior table.scoreR w (diracRule (fun _ ↦ 1) 0) = 1 / 2 := by
  refine ⟨(feasible_diracRule_zero_iff _ _ _ _).2 ⟨fun _ ↦ rfl, fun _ _ _ ↦ le_rfl, ?_⟩, ?_⟩
  · intro o ho i r
    simp only [table, RationalTable.outsideR, Option.map_some, Option.mem_def,
      Option.some.injEq] at ho
    subst ho
    rw [eq_prof r]
    generalize r () = x
    simp only [RationalTable.valueR, table, prof]
    fin_cases x <;> norm_num
  · rw [objective_diracRule_zero, sum_profile]
    simp only [prior_weights, RationalTable.scoreR, table, prof]
    norm_num

/-- The exact search computes the optimum `1/2` over feasible deterministic payment-free rules of
`table` under its uniform prior. Rules with charges are outside this search. -/
theorem optPaymentFree_table : table.optPaymentFree = ((1 / 2 : ℚ) : WithBot ℚ) := by
  rw [table.optPaymentFree_eq_coe_iff _ prior prior_weights 0]
  exact ⟨⟨_, (const_feasible 0).1, by rw [(const_feasible 0).2]; norm_num⟩,
    fun a ha ↦ by
      have := objective_le_half ((feasible_diracRule_zero_iff _ _ _ _).1 ha).2.1 0
      push_cast
      linarith⟩

/-- On `table`, offer `B` to the low type and the even lottery over `A` and `C` to the high type,
both without charge. -/
def lottery : Rule Types (Fin 3) := fun r ↦
  (if r () = 0 then .single 1 else
    .duple 0 2 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num), 0)

theorem lottery_feasible :
    IsPaymentFree lottery ∧ Feasible table.allowR table.valueR table.outsideR lottery := by
  refine ⟨fun _ _ ↦ rfl, fun r o ho ↦ absurd rfl ho, ?_, ?_⟩
  · intro i r s
    rw [eq_prof r, Function.update_eq_const_of_subsingleton,
      eq_prof (Function.const Unit s), Function.const_apply]
    generalize r () = x
    fin_cases x <;> fin_cases s <;>
      simp [payoff, lottery, prof, Fin.sum_univ_three, Finsupp.single_apply,
        RationalTable.valueR, table] <;> norm_num
  · intro i r
    rw [eq_prof r]
    generalize r () = x
    fin_cases x <;>
      simp [payoff, lottery, prof, Fin.sum_univ_three, Finsupp.single_apply,
        RationalTable.valueR, table]

/-- Under the uniform prior the lottery has value `3/4`, whatever the charge weights. -/
theorem lottery_objective (w : Reports Types → Unit → ℝ) :
    objective prior table.scoreR w lottery = 3 / 4 := by
  rw [objective, sum_profile]
  simp [prior_weights, lottery, prof, Fin.sum_univ_three, Finsupp.single_apply,
    RationalTable.scoreR, table]
  norm_num

/-- **Strict gap.** On `table` under its uniform prior, the payment-free lottery rule is feasible
and strictly better than every feasible binary payment-free rule, whatever the charge weights.
Rules with nonzero charges are not compared. -/
theorem strict_gap (w : Reports Types → Unit → ℝ) :
    IsPaymentFree lottery ∧ Feasible table.allowR table.valueR table.outsideR lottery ∧
      ∀ f, IsBinary f → IsPaymentFree f → Feasible table.allowR table.valueR table.outsideR f →
        objective prior table.scoreR w f < objective prior table.scoreR w lottery := by
  refine ⟨lottery_feasible.1, lottery_feasible.2, fun f hb hpf hf ↦ ?_⟩
  by_contra hlt
  obtain ⟨a, ha, hk⟩ := (exists_binary_paymentFree_iff _ _ _ prior _ w _).1
    ⟨f, hb, hpf, hf, not_lt.1 hlt⟩
  have := objective_le_half ((feasible_diracRule_zero_iff _ _ _ _).1 ha).2.1 w
  rw [lottery_objective] at hk
  linarith

/-- The point prior with all mass on the low type; the high type keeps mass `0` but can still be
reported. -/
def lowPrior : StdSimplex ℝ (Reports Types) :=
  StdSimplex.ofWeights (fun r ↦ if r () = 0 then 1 else 0) (fun r ↦ by split_ifs <;> norm_num)
    (by rw [sum_profile]; simp [prof])

/-- **Prior sensitivity.** On `table` with all mass on the low type, the constant `B` has value
`1` and no payment-free rule, deterministic or not, does better, so the strict gap depends on
the uniform prior. -/
theorem no_gap_at_point_prior (w : Reports Types → Unit → ℝ) :
    Feasible table.allowR table.valueR table.outsideR (diracRule (fun _ ↦ 1) 0) ∧
      objective lowPrior table.scoreR w (diracRule (fun _ ↦ 1) 0) = 1 ∧
      ∀ f, IsPaymentFree f → objective lowPrior table.scoreR w f ≤ 1 := by
  refine ⟨(const_feasible w).1, ?_, fun f hf ↦ objective_le_of_score_le _ _ (fun r o ↦ ?_) hf⟩
  · rw [objective_diracRule_zero, sum_profile]
    simp [lowPrior, RationalTable.scoreR, table, prof]
  · simp only [RationalTable.scoreR, table]
    split_ifs <;> norm_num

namespace PostedPrice

/-- A single buyer: outcome `1` is a sale; the item is worth `1` to the low type and `3` to the
high type. -/
def buyerValue : ∀ _ : Unit, Fin 2 → Fin 2 → ℝ :=
  fun _ t o ↦ if o = 1 then (if t = 1 then 3 else 1) else 0

/-- The prior with high-type mass `q` and low-type mass `1 - q`. -/
def pricePrior (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : StdSimplex ℝ (Reports Types) :=
  StdSimplex.ofWeights (fun r ↦ if r () = 1 then q else 1 - q)
    (fun r ↦ by split_ifs <;> linarith) (by rw [sum_profile]; simp [prof])

/-- Sell to both types at price `1`. -/
def price1 : Rule Types (Fin 2) := diracRule (fun _ ↦ 1) fun _ _ ↦ 1

/-- Sell only to the high type, at price `3` (the indifferent high type buys). -/
def price3 : Rule Types (Fin 2) :=
  diracRule (fun r ↦ if r () = 1 then 1 else 0) fun r _ ↦ if r () = 1 then 3 else 0

theorem price1_feasible : Feasible (fun _ _ ↦ True) buyerValue (some 0) price1 := by
  refine ⟨fun _ _ h ↦ absurd trivial h, fun i r s ↦ ?_, fun i r ↦ ?_⟩
  · simp [price1]
  · rw [eq_prof r]
    generalize r () = x
    fin_cases x <;> simp [price1, buyerValue, prof]

theorem price3_feasible : Feasible (fun _ _ ↦ True) buyerValue (some 0) price3 := by
  refine ⟨fun _ _ h ↦ absurd trivial h, fun i r s ↦ ?_, fun i r ↦ ?_⟩
  · rw [eq_prof r, Function.update_eq_const_of_subsingleton,
      eq_prof (Function.const Unit s), Function.const_apply]
    generalize r () = x
    fin_cases x <;> fin_cases s <;> simp [price3, buyerValue, prof]
  · rw [eq_prof r]
    generalize r () = x
    fin_cases x <;> simp [price3, buyerValue, prof]

theorem price1_revenue (q : ℝ) (h0 h1) :
    objective (pricePrior q h0 h1) 0 (fun _ _ ↦ 1) price1 = 1 := by
  rw [price1, objective_diracRule, sum_profile]
  simp [pricePrior, prof]

theorem price3_revenue (q : ℝ) (h0 h1) :
    objective (pricePrior q h0 h1) 0 (fun _ _ ↦ 1) price3 = 3 * q := by
  rw [price3, objective_diracRule, sum_profile]
  simp [pricePrior, prof]
  ring

/-- **The prior reverses the ranking** of two fixed deterministic prices on one table: the
price `3` earns strictly more than the price `1` at high-type mass `1/2`, and strictly less at
mass `1/4`. By `price1_revenue` and `price3_revenue` the revenues are `1` and `3 q`
(`3/2` and `3/4` here). Neither price is claimed optimal. -/
theorem prior_reverses_ranking :
    objective (pricePrior (1 / 2) (by norm_num) (by norm_num)) 0 (fun _ _ ↦ 1) price1 <
        objective (pricePrior (1 / 2) (by norm_num) (by norm_num)) 0 (fun _ _ ↦ 1) price3 ∧
      objective (pricePrior (1 / 4) (by norm_num) (by norm_num)) 0 (fun _ _ ↦ 1) price3 <
        objective (pricePrior (1 / 4) (by norm_num) (by norm_num)) 0 (fun _ _ ↦ 1) price1 := by
  simp only [price1_revenue, price3_revenue]
  norm_num

/-- The outside option as a contract: no sale, charge `0`. -/
def outContract : Contract Unit (Fin 2) := (.single 0, 0)

/-- The sale contract at price `p`. -/
def saleContract (p : ℝ) : Contract Unit (Fin 2) := (.single 1, fun _ ↦ p)

theorem toTable_price1 : toTable price1 = fun _ ↦ saleContract 1 := rfl

open Classical in
/-- **Duplicate rows.** Both types get the same contract at price `1`, so the menu has
one entry, two with the outside option, below the bounds `2` and `3`. -/
theorem card_menu_price1 :
    (menu (toTable price1)).card = 1 ∧ (menuWithOutside (toTable price1) outContract).card = 2 := by
  have hm : menu (toTable price1) = {saleContract 1} := by
    rw [toTable_price1, menu, image_const univ_nonempty]
  have hne : outContract ≠ saleContract 1 := by
    intro h
    have := congrFun (congrArg Prod.snd h) ()
    simp [outContract, saleContract] at this
  refine ⟨by rw [hm, card_singleton], ?_⟩
  rw [menuWithOutside, hm, card_insert_of_notMem (by simpa using hne), card_singleton]

open Classical in
/-- **Zero-utility ties.** On the price-`3` menu the high type is indifferent between
buying and the outside option. Both selections are utility-maximizing choices, with revenues
`3 q` and `0`; these differ exactly when the high type has mass `q > 0`. -/
theorem tie_choices (q : ℝ) (h0 h1) :
    IsChoice (payoff buyerValue ()) {outContract, saleContract 3}
        (fun t ↦ if t = 1 then saleContract 3 else outContract) ∧
      IsChoice (payoff buyerValue ()) {outContract, saleContract 3} (fun _ ↦ outContract) ∧
      designerValue (fun t ↦ (pricePrior q h0 h1).weights (prof t)) (fun _ c ↦ c.2 ())
          (fun t ↦ if t = 1 then saleContract 3 else outContract) = 3 * q ∧
      designerValue (fun t ↦ (pricePrior q h0 h1).weights (prof t)) (fun _ c ↦ c.2 ())
          (fun _ ↦ outContract) = 0 := by
  have hU : ∀ t, payoff buyerValue () t outContract = 0 ∧
      payoff buyerValue () t (saleContract 3) = (if t = 1 then 3 else 1) - 3 := fun t ↦ by
    simp [payoff, outContract, saleContract, buyerValue, Finsupp.single_apply]
  refine ⟨fun t ↦ ⟨?_, fun e he ↦ ?_⟩, fun t ↦ ⟨by simp, fun e he ↦ ?_⟩, ?_, ?_⟩
  · fin_cases t <;> simp
  · rcases mem_insert.1 he with rfl | he
    · fin_cases t <;> simp [hU]
    · rw [mem_singleton.1 he]
      fin_cases t <;> simp [hU]
  · rcases mem_insert.1 he with rfl | he
    · exact le_rfl
    · rw [mem_singleton.1 he, (hU t).1, (hU t).2]
      fin_cases t <;> simp
  · simp [designerValue, Fin.sum_univ_two, pricePrior, prof, saleContract, outContract]
    ring
  · simp [designerValue, outContract]

end PostedPrice

end MathlibExt.GameTheory.MechanismDesign.FiniteSynthesis.DeterministicGap
