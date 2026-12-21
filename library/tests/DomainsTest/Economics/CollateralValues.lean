/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.CollateralValues
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Tests for fundamental, collateral and liquidity values

A linear utility has its weights as partial derivatives. In an economy with one future state and
two goods, food, which perishes, and housing, which lasts, a consumer who values total consumption
holds one unit of each good at each spot and sells one share of a security that promises two
units of account against one house as collateral. The house delivers only its value, so the
security delivers one unit of account. At the prices of the example the house has fundamental
value $2$ and collateral value $1$, the security has fundamental value $1$ and liquidity value
$1$, equal to the collateral value of the house, and the leveraged purchase of the house costs its
fundamental value.

In an economy with one consumer, no security and two perishable goods whose prices are
proportional to their weights in a linear utility, consuming the endowment is a collateral
equilibrium with a financially interior plan, so the marginal utility of income in the state is
$1$ when computed with either good, and so is that at date $0$.
-/

namespace DomainsTest.Economics.CollateralValues

open WantedExt.Economics Domains.Economics.CollateralValues

variable {S L : ℕ}

-- The linear utility that weighs good `tl` by `wt t l`.
def weighted (wt : CommodityBundle S L) (y : CommodityBundle S L) : ℝ :=
  ∑ t, ∑ l, wt t l * y t l

theorem hasLineDerivAt_weighted (wt x v : CommodityBundle S L) :
    HasLineDerivAt ℝ (weighted wt) (weighted wt v) x v := by
  have h : (fun t : ℝ => weighted wt (x + t • v)) =
      fun t => weighted wt x + t * weighted wt v := by
    funext t
    simp only [weighted, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  unfold HasLineDerivAt
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (weighted wt v)).const_add (weighted wt x)

theorem lineDeriv_weighted (wt x v : CommodityBundle S L) :
    lineDeriv ℝ (weighted wt) x v = weighted wt v :=
  (hasLineDerivAt_weighted wt x v).lineDeriv

theorem weighted_single (wt : CommodityBundle S L) (t : Option (Fin S)) (k : Fin L) :
    weighted wt (Pi.single t (Pi.single k 1)) = wt t k := by
  unfold weighted
  rw [Finset.sum_eq_single t (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp),
    Finset.sum_eq_single k (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
  simp

theorem marginalUtility_weighted (wt x : CommodityBundle S L) (s : Fin S) (k : Fin L) :
    marginalUtility (weighted wt) x s k = wt (some s) k := by
  rw [marginalUtility, lineDeriv_weighted, weighted_single]

theorem contDiff_weighted (wt : CommodityBundle S L) : ContDiff ℝ 1 (weighted wt) :=
  ContDiff.sum fun t _ => ContDiff.sum fun l _ => contDiff_const.mul (by fun_prop)

/-! ### Food and housing -/

-- Food perishes and housing lasts: what is left in the state of a date-0 bundle is its housing.
def housingLasts : Fin 1 → (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := fun _ =>
  { toFun := fun y => ![0, y 1]
    map_add' := fun y z => by ext i; fin_cases i <;> simp
    map_smul' := fun r y => by ext i; fin_cases i <;> simp }

-- The security promises two units of account.
def twoPromise : Fin 1 → Fin 1 × CommodityPrices 1 2 → ℝ := fun _ _ => 2

-- Its collateral is one house.
def oneHouse : Fin 1 → Fin 2 → ℝ := fun _ => ![0, 1]

-- Food costs `1` at both spots; a house costs `3` at date 0 and `1` in the state.
def housePrices : CommodityPrices 1 2 :=
  ⟨fun t => t.elim ![1, 3] fun _ => ![1, 1], by
    intro t l
    rcases t with _ | s <;> fin_cases l <;> simp⟩

-- The security costs `2`.
def securityPrice : SecurityPrices 1 := ⟨fun _ => 2, fun _ => by norm_num⟩

-- One unit of each good at each spot, buying nothing and selling one share of the security.
def housePlan : CollateralPlan 1 2 1 := ⟨fun _ => ![1, 1], 0, fun _ => 1⟩

-- The consumer values total consumption.
def total : CommodityBundle 1 2 → ℝ := weighted 1

theorem marginalUtilityOfIncome_house :
    marginalUtilityOfIncome total housePrices housePlan.consumption 0 = 1 := by
  have key : ∀ l : Fin 2,
      (1 : CommodityBundle 1 2) (some 0) l / housePrices.val (some 0) l = 1 := by
    intro l
    fin_cases l <;> simp [housePrices]
  rw [marginalUtilityOfIncome, dite_eq_left ⟨0, by simp [housePlan]⟩, total,
    marginalUtility_weighted]
  exact key _

theorem dateZeroMarginalUtility_food :
    dateZeroMarginalUtility housingLasts total housePrices housePlan.consumption 0 = 1 := by
  rw [dateZeroMarginalUtility, Fin.sum_univ_one, marginalUtilityOfIncome_house]
  simp [total, lineDeriv_weighted, weighted_single, housingLasts, housePrices, dotProduct,
    Fin.sum_univ_two]

theorem dateZeroMarginalUtility_housing :
    dateZeroMarginalUtility housingLasts total housePrices housePlan.consumption 1 = 2 := by
  rw [dateZeroMarginalUtility, Fin.sum_univ_one, marginalUtilityOfIncome_house]
  simp [total, lineDeriv_weighted, weighted_single, housingLasts, housePrices, dotProduct,
    Fin.sum_univ_two]
  norm_num

-- The house is all collateral, so the marginal utility of income at date 0 is computed with food.
theorem dateZeroMarginalUtilityOfIncome_house :
    dateZeroMarginalUtilityOfIncome housingLasts oneHouse total housePrices housePlan = 1 := by
  have hcoll : requiredCollateral oneHouse housePlan.sales = ![0, 1] := by
    ext k
    fin_cases k <;> simp [requiredCollateral, oneHouse, housePlan]
  have hex : ∃ ℓ, requiredCollateral oneHouse housePlan.sales ℓ < housePlan.consumption none ℓ :=
    ⟨0, by rw [hcoll]; simp [housePlan]⟩
  have hl : hex.choose = 0 := by
    have hspec := hex.choose_spec
    generalize hex.choose = l at hspec ⊢
    rw [hcoll] at hspec
    fin_cases l
    · rfl
    · simp [housePlan] at hspec
  rw [dateZeroMarginalUtilityOfIncome, dite_eq_left hex, hl, dateZeroMarginalUtility_food]
  simp [housePrices]

theorem securityMarginalUtility_house :
    securityMarginalUtility housingLasts twoPromise oneHouse total housePrices
      housePlan.consumption 0 = 1 := by
  rw [securityMarginalUtility, Fin.sum_univ_one, marginalUtilityOfIncome_house, one_mul]
  simp [securityDelivery, twoPromise, oneHouse, housingLasts, housePrices, dotProduct,
    Fin.sum_univ_two]

theorem goodFundamentalValue_housing :
    goodFundamentalValue housingLasts oneHouse total housePrices housePlan 1 = 2 := by
  rw [goodFundamentalValue, dateZeroMarginalUtility_housing,
    dateZeroMarginalUtilityOfIncome_house, div_one]

-- A house costs more than its fundamental value.
theorem goodCollateralValue_housing :
    goodCollateralValue housingLasts oneHouse total housePrices housePlan 1 = 1 := by
  rw [goodCollateralValue, goodFundamentalValue_housing]
  simp [housePrices]
  norm_num

-- Food costs its fundamental value.
theorem goodCollateralValue_food :
    goodCollateralValue housingLasts oneHouse total housePrices housePlan 0 = 0 := by
  rw [goodCollateralValue, goodFundamentalValue, dateZeroMarginalUtility_food,
    dateZeroMarginalUtilityOfIncome_house]
  simp [housePrices]

theorem bundleFundamentalValue_oneHouse :
    bundleFundamentalValue housingLasts oneHouse total housePrices housePlan (oneHouse 0) = 2 := by
  rw [bundleFundamentalValue, dateZeroMarginalUtilityOfIncome_house, div_one,
    bundleMarginalUtility, Fin.sum_univ_two, dateZeroMarginalUtility_food,
    dateZeroMarginalUtility_housing]
  simp [oneHouse]

theorem bundleCollateralValue_oneHouse :
    bundleCollateralValue housingLasts oneHouse total housePrices housePlan (oneHouse 0) = 1 := by
  rw [bundleCollateralValue, bundleFundamentalValue_oneHouse]
  simp [housePrices, oneHouse, dotProduct, Fin.sum_univ_two]
  norm_num

theorem securityFundamentalValue_house :
    securityFundamentalValue housingLasts twoPromise oneHouse total housePrices housePlan 0 =
      1 := by
  rw [securityFundamentalValue, securityMarginalUtility_house,
    dateZeroMarginalUtilityOfIncome_house, div_one]

-- The security sells above its fundamental value, by the collateral value of the house.
theorem liquidityValue_house :
    liquidityValue housingLasts twoPromise oneHouse total housePrices securityPrice housePlan 0 =
      bundleCollateralValue housingLasts oneHouse total housePrices housePlan (oneHouse 0) := by
  rw [liquidityValue, securityFundamentalValue_house, bundleCollateralValue_oneHouse]
  simp [securityPrice]
  norm_num

-- The down payment on a house bought with the security is `1`, its fundamental value.
theorem leveragedPurchasePrice_house :
    leveragedPurchasePrice oneHouse housePrices securityPrice 0 = 1 := by
  simp [leveragedPurchasePrice, oneHouse, housePrices, securityPrice, dotProduct,
    Fin.sum_univ_two]
  norm_num

theorem leveragedPurchaseFundamentalValue_house :
    leveragedPurchaseFundamentalValue housingLasts twoPromise oneHouse total housePrices
      housePlan 0 = 1 := by
  rw [leveragedPurchaseFundamentalValue, bundleFundamentalValue_oneHouse,
    securityFundamentalValue_house]
  norm_num

/-! ### An equilibrium with two goods consumed -/

-- Both goods perish.
def perishable : Fin 1 → (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := fun _ => 0

-- One unit of each good at each spot.
def unitEndowment : Fin 1 → CommodityBundle 1 2 := fun _ _ => ![1, 1]

-- The second good weighs twice the first.
def weights : CommodityBundle 1 2 := fun _ => ![1, 2]

def utilities : Fin 1 → CommodityBundle 1 2 → ℝ := fun _ => weighted weights

-- There is no security.
def noPromise : Fin 0 → Fin 1 × CommodityPrices 1 2 → ℝ := fun j => j.elim0

def noCollateral : Fin 0 → Fin 2 → ℝ := fun j => j.elim0

-- Prices are the weights.
def weightPrices : CommodityPrices 1 2 :=
  ⟨fun _ => ![1, 2], by intro t l; fin_cases l <;> simp⟩

def noSecurityPrices : SecurityPrices 0 := ⟨0, le_rfl⟩

-- The consumer consumes the endowment.
def endowmentPlan : Fin 1 → CollateralPlan 1 2 0 := fun _ => ⟨fun _ => ![1, 1], 0, 0⟩

theorem isCollateralEquilibrium_endowmentPlan :
    isCollateralEquilibrium perishable unitEndowment utilities noPromise noCollateral
      weightPrices noSecurityPrices endowmentPlan := by
  have hmem : ∀ i, endowmentPlan i ∈ collateralBudgetSet perishable noPromise noCollateral
      (unitEndowment i) weightPrices noSecurityPrices := by
    intro i
    refine ⟨fun t k => ?_, le_rfl, le_rfl, le_rfl, fun k => ?_, fun s => ?_⟩
    · fin_cases k <;> simp [endowmentPlan]
    · fin_cases k <;> simp [requiredCollateral, endowmentPlan]
    · simp [endowmentPlan, unitEndowment, perishable, portfolioDelivery]
  refine ⟨hmem, ?_, by simp [endowmentPlan], fun i b hb => ?_⟩
  · ext t k
    rcases t with _ | s <;> simp [endowmentPlan, unitEndowment, survivingGoods, perishable]
  · obtain ⟨-, -, -, h0, -, hs⟩ := hb
    have h1 := hs 0
    simp only [perishable, LinearMap.zero_apply, dotProduct_zero, portfolioDelivery,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h0 h1
    simp [noSecurityPrices, weightPrices, unitEndowment, dotProduct, Fin.sum_univ_two] at h0 h1
    simp [utilities, weighted, weights, endowmentPlan, Fintype.sum_option, Fin.sum_univ_two]
    linarith

theorem isFinanciallyInterior_endowmentPlan :
    IsFinanciallyInterior noCollateral (utilities 0) (endowmentPlan 0) := by
  refine ⟨fun t => Pi.lt_def.2 ⟨fun k => ?_, 0, by simp [endowmentPlan]⟩,
    Pi.lt_def.2 ⟨fun k => ?_, 0, by simp [requiredCollateral, endowmentPlan]⟩,
    (contDiff_weighted weights).contDiffAt⟩
  · fin_cases k <;> simp [endowmentPlan]
  · fin_cases k <;> simp [requiredCollateral, endowmentPlan]

theorem marginalUtilityOfIncome_eq_endowmentPlan :
    ∀ ℓ, 0 < (endowmentPlan 0).consumption (some 0) ℓ →
      marginalUtilityOfIncome (utilities 0) weightPrices (endowmentPlan 0).consumption 0 =
        marginalUtility (utilities 0) (endowmentPlan 0).consumption 0 ℓ /
          weightPrices.val (some 0) ℓ :=
  (marginalUtilityOfIncome_eq_of_isCollateralEquilibrium (fun j => j.elim0)
    isCollateralEquilibrium_endowmentPlan isFinanciallyInterior_endowmentPlan).1 0

-- The marginal utility of income in the state is `1`, computed with the first good.
example :
    marginalUtilityOfIncome (utilities 0) weightPrices (endowmentPlan 0).consumption 0 = 1 := by
  rw [marginalUtilityOfIncome_eq_endowmentPlan 0 (by simp [endowmentPlan]), utilities,
    marginalUtility_weighted]
  simp [weights, weightPrices]

-- It is also `1` computed with the second good.
example :
    marginalUtilityOfIncome (utilities 0) weightPrices (endowmentPlan 0).consumption 0 = 1 := by
  rw [marginalUtilityOfIncome_eq_endowmentPlan 1 (by simp [endowmentPlan]), utilities,
    marginalUtility_weighted]
  simp [weights, weightPrices]

-- The marginal utility of income at date 0 is `1`, computed with the second good.
example : dateZeroMarginalUtilityOfIncome perishable noCollateral (utilities 0) weightPrices
      (endowmentPlan 0) = 1 := by
  rw [(marginalUtilityOfIncome_eq_of_isCollateralEquilibrium (fun j => j.elim0)
    isCollateralEquilibrium_endowmentPlan isFinanciallyInterior_endowmentPlan).2 1
    (by simp [requiredCollateral, endowmentPlan])]
  simp [dateZeroMarginalUtility, utilities, lineDeriv_weighted, weighted_single, weights,
    weightPrices, perishable]

end DomainsTest.Economics.CollateralValues
