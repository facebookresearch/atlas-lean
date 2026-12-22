/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.CollateralConstrainedEfficiency
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for constrained efficiency of collateral equilibrium

* One state, one perishable good, two consumers each endowed with a unit at each spot, and no
  securities. With utility $x_0 + x_1$ for both, consuming the endowments at prices $1$ is a
  collateral equilibrium, and the admissible family that moves the first consumer's date-$0$ unit
  to the second consumer does not Pareto dominate it, as the theorem says.
* If the first consumer's utility is constant instead, which is not strictly monotone, the same
  plans still form a collateral equilibrium, and that admissible family Pareto dominates them:
  the theorem needs strict monotonicity.
-/

@[expose] public noncomputable section

namespace DomainsTest.Economics.CollateralConstrainedEfficiency

open WantedExt.Economics Domains.Economics.CollateralConstrainedEfficiency

/-! ### One perishable good and no securities -/

/-- Nothing remains at date $1$ of what is consumed at date $0$. -/
def perishable : Fin 1 → (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) := fun _ => 0

/-- Each consumer is endowed with one unit at each spot. -/
def unitEndowment : Fin 2 → CommodityBundle 1 1 := fun _ _ _ => 1

/-- No promises, as there are no securities. -/
def noPromise : Fin 0 → Fin 1 × CommodityPrices 1 1 → ℝ := Fin.elim0

/-- No collateral, as there are no securities. -/
def noCollateral : Fin 0 → Fin 1 → ℝ := Fin.elim0

/-- Prices $1$ at both spots. -/
def unitPrices : CommodityPrices 1 1 := ⟨fun _ _ => 1, fun _ _ => one_pos⟩

/-- The price system of no securities. -/
def noSecurityPrices : SecurityPrices 0 := ⟨0, le_rfl⟩

/-- Utility $x_0 + x_1$. -/
def totalUtility (x : CommodityBundle 1 1) : ℝ := x none 0 + x (some 0) 0

/-- Each consumer consumes the endowment. -/
def endowmentPlans : Fin 2 → CollateralPlan 1 1 0 := fun _ => ⟨fun _ _ => 1, 0, 0⟩

/-- The first consumer's date-$0$ unit goes to the second consumer. -/
def transferPlans : Fin 2 → CollateralPlan 1 1 0 :=
  ![⟨fun t _ => t.elim 0 fun _ => 1, 0, 0⟩, ⟨fun t _ => t.elim 2 fun _ => 1, 0, 0⟩]

-- The budget set of the example: consumption at most one unit at each spot.
theorem mem_collateralBudgetSet_iff (i : Fin 2) (b : CollateralPlan 1 1 0) :
    b ∈ collateralBudgetSet perishable noPromise noCollateral (unitEndowment i) unitPrices
        noSecurityPrices ↔
      0 ≤ b.consumption ∧ b.consumption none 0 ≤ 1 ∧ b.consumption (some 0) 0 ≤ 1 := by
  constructor
  · rintro ⟨hx, -, -, h0, -, h1⟩
    refine ⟨hx, ?_, ?_⟩
    · simpa [unitPrices, unitEndowment, noSecurityPrices, dotProduct] using h0
    · simpa [unitPrices, unitEndowment, perishable, portfolioDelivery, dotProduct] using h1 0
  · rintro ⟨hx, h0, h1⟩
    refine ⟨hx, fun j => j.elim0, fun j => j.elim0, ?_, ?_, fun s => ?_⟩
    · simpa [unitPrices, unitEndowment, noSecurityPrices, dotProduct] using h0
    · simpa [requiredCollateral] using hx none
    · obtain rfl : s = 0 := Subsingleton.elim _ _
      simpa [unitPrices, unitEndowment, perishable, portfolioDelivery, dotProduct] using h1

/-- The transfer of the first consumer's date-$0$ unit to the second consumer is admissible at
prices $1$. -/
theorem isAdmissible_transferPlans :
    IsAdmissible perishable unitEndowment noPromise noCollateral unitPrices transferPlans := by
  refine ⟨fun i => ⟨fun t l => ?_, fun j => j.elim0, fun j => j.elim0⟩, ?_, ?_,
    fun i => fun l => ?_, fun i s => ?_⟩
  · fin_cases i <;> cases t <;> norm_num [transferPlans]
  · funext t l
    cases t <;> norm_num [transferPlans, unitEndowment, survivingGoods, perishable,
      Fin.sum_univ_two]
  · funext j
    exact j.elim0
  · fin_cases i <;> simp [requiredCollateral, transferPlans]
  · obtain rfl : s = 0 := Subsingleton.elim _ _
    fin_cases i <;>
      simp [transferPlans, portfolioDelivery, unitEndowment, unitPrices, perishable, dotProduct]

/-! ### Both consumers strictly monotone -/

/-- With utility $x_0 + x_1$ for both consumers, consuming the endowments is a collateral
equilibrium at prices $1$. -/
theorem isCollateralEquilibrium_totalUtility :
    isCollateralEquilibrium perishable unitEndowment (fun _ => totalUtility) noPromise
      noCollateral unitPrices noSecurityPrices endowmentPlans := by
  refine ⟨fun i => ?_, ?_, ?_, fun i b hb => ?_⟩
  · rw [mem_collateralBudgetSet_iff]
    exact ⟨fun _ _ => zero_le_one, le_rfl, le_rfl⟩
  · funext t l
    cases t <;> norm_num [endowmentPlans, unitEndowment, survivingGoods, perishable]
  · funext j
    exact j.elim0
  · rw [mem_collateralBudgetSet_iff] at hb
    obtain ⟨-, h0, h1⟩ := hb
    simp only [totalUtility, endowmentPlans]
    linarith

/-- With utility $x_0 + x_1$ for both consumers, the theorem applies: the transfer of the first
consumer's date-$0$ unit, an admissible family, does not Pareto dominate the equilibrium. -/
theorem not_paretoDominates_transferPlans :
    ¬ ((∀ i, totalUtility (endowmentPlans i).consumption ≤
        totalUtility (transferPlans i).consumption) ∧
      ∃ i, totalUtility (endowmentPlans i).consumption <
        totalUtility (transferPlans i).consumption) := by
  refine not_paretoDominates_of_isCollateralEquilibrium perishable unitEndowment
    (fun _ => totalUtility) noPromise noCollateral (fun _ _ _ => le_rfl) ?_
    isCollateralEquilibrium_totalUtility isAdmissible_transferPlans
  rintro _ x y - hxy (⟨s, l, hlt⟩ | ⟨l, -, hlt⟩)
  · obtain rfl : s = 0 := Subsingleton.elim _ _
    obtain rfl : l = 0 := Subsingleton.elim _ _
    simp only [totalUtility]
    linarith [hxy none 0]
  · obtain rfl : l = 0 := Subsingleton.elim _ _
    simp only [totalUtility]
    linarith [hxy (some 0) 0]

/-! ### A satiated consumer -/

/-- The first consumer is satiated, with constant utility $0$; the second has utility
$x_0 + x_1$. -/
def satiatedUtility : Fin 2 → CommodityBundle 1 1 → ℝ := ![fun _ => 0, totalUtility]

/-- With a satiated first consumer, consuming the endowments is still a collateral equilibrium
at prices $1$. -/
theorem isCollateralEquilibrium_satiatedUtility :
    isCollateralEquilibrium perishable unitEndowment satiatedUtility noPromise noCollateral
      unitPrices noSecurityPrices endowmentPlans := by
  obtain ⟨hbud, hcom, hsec, hopt⟩ := isCollateralEquilibrium_totalUtility
  refine ⟨hbud, hcom, hsec, fun i b hb => ?_⟩
  fin_cases i
  · simp [satiatedUtility]
  · exact hopt 1 b hb

/-- With a satiated first consumer, the admissible transfer of the first consumer's date-$0$ unit
Pareto dominates the collateral equilibrium: without strict monotonicity the conclusion of the
theorem fails. -/
theorem paretoDominates_transferPlans_satiatedUtility :
    (∀ i, satiatedUtility i (endowmentPlans i).consumption ≤
        satiatedUtility i (transferPlans i).consumption) ∧
      ∃ i, satiatedUtility i (endowmentPlans i).consumption <
        satiatedUtility i (transferPlans i).consumption := by
  refine ⟨fun i => ?_, 1, ?_⟩
  · fin_cases i <;> norm_num [satiatedUtility, totalUtility, endowmentPlans, transferPlans]
  · norm_num [satiatedUtility, totalUtility, endowmentPlans, transferPlans]

end DomainsTest.Economics.CollateralConstrainedEfficiency
