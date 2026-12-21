/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.DurableGoodsEquilibrium
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Walrasian and GEI equilibrium with durable goods

One state, one good of which half survives to date $1$, one consumer endowed with a unit at
each spot, with utility $x_0 + x_1$:

* at prices $3/2$ at date $0$ and $1$ at date $1$, consuming $(1, 3/2)$ is a Walrasian
  equilibrium, and at prices $1$ and $1$ it is not;
* with a bond paying $1$ in the state, priced at $1$, the same consumption with no trade in the
  bond is a GEI equilibrium;
* a security promising $1/2$, backed by $2$ units of the good, delivers its promise at those
  prices, so its collateral budget set is the GEI budget set cut down by the collateral
  requirement.
-/

@[expose] public noncomputable section

namespace DomainsTest.Economics.DurableGoodsEquilibrium

open WantedExt.Economics Domains.Economics.DurableGoodsEquilibrium

/-- Half of the date-$0$ good survives to the state at date $1$. -/
def halfDurable : Fin 1 → (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) := fun _ => (1 / 2 : ℝ) • LinearMap.id

/-- The consumer's endowment: one unit at each spot. -/
def unitEndowment : Fin 1 → CommodityBundle 1 1 := fun _ _ _ => 1

/-- The consumer's utility $x_0 + x_1$. -/
def totalUtility : Fin 1 → CommodityBundle 1 1 → ℝ := fun _ x => x none 0 + x (some 0) 0

/-- Prices $3/2$ at date $0$ and $1$ at date $1$. -/
def durablePrices : CommodityPrices 1 1 :=
  ⟨fun t _ => Option.elim t (3 / 2) (fun _ => 1), by intro t l; cases t <;> norm_num⟩

/-- Prices $1$ at both dates. -/
def flatPrices : CommodityPrices 1 1 := ⟨fun _ _ => 1, fun _ _ => one_pos⟩

/-- Consumption of $1$ at date $0$ and $3/2$ at date $1$. -/
def endowmentConsumption : Fin 1 → CommodityBundle 1 1 :=
  fun _ t _ => Option.elim t 1 (fun _ => 3 / 2)

-- The value of a bundle and the surviving goods, for one state and one good.
theorem bundleValue_one (p : CommodityPrices 1 1) (x : CommodityBundle 1 1) :
    bundleValue p x = p.val none 0 * x none 0 + p.val (some 0) 0 * x (some 0) 0 := by
  simp [bundleValue, Fintype.sum_option, dotProduct]

theorem survivingGoods_halfDurable (x₀ : Fin 1 → ℝ) :
    survivingGoods halfDurable x₀ none 0 = 0 ∧
      survivingGoods halfDurable x₀ (some 0) 0 = 1 / 2 * x₀ 0 := by
  simp [survivingGoods, halfDurable]

theorem mem_walrasianBudgetSet {i : Fin 1} {p : CommodityPrices 1 1} {y : CommodityBundle 1 1} :
    y ∈ walrasianBudgetSet halfDurable (unitEndowment i) p ↔ 0 ≤ y ∧
      p.val none 0 * y none 0 + p.val (some 0) 0 * y (some 0) 0 ≤
        p.val none 0 + p.val (some 0) 0 + p.val (some 0) 0 * (1 / 2 * y none 0) := by
  simp only [walrasianBudgetSet, Set.mem_ofPred_eq, bundleValue_one,
    (survivingGoods_halfDurable _).1, (survivingGoods_halfDurable _).2]
  simp [unitEndowment]

/-- At prices $3/2$ and $1$, consuming $(1, 3/2)$ is a Walrasian equilibrium. -/
theorem isWalrasianEquilibrium_durablePrices :
    IsWalrasianEquilibrium halfDurable unitEndowment totalUtility durablePrices
      endowmentConsumption := by
  refine ⟨?_, fun i => ?_, fun i y hy => ?_⟩
  · funext t l
    fin_cases l
    cases t with
    | none => simp [endowmentConsumption, unitEndowment, survivingGoods]
    | some s =>
      fin_cases s
      simp [endowmentConsumption, unitEndowment, survivingGoods, halfDurable]
      norm_num
  · rw [mem_walrasianBudgetSet]
    refine ⟨fun t l => ?_, ?_⟩
    · cases t <;> norm_num [endowmentConsumption]
    · simp [durablePrices, endowmentConsumption]
      norm_num
  · rw [mem_walrasianBudgetSet] at hy
    obtain ⟨-, hy⟩ := hy
    simp only [durablePrices] at hy
    simp only [totalUtility, endowmentConsumption]
    simp at hy ⊢
    linarith

/-- At prices $1$ and $1$, consuming $(1, 3/2)$ is no Walrasian equilibrium: the consumer would
rather consume $4$ at date $0$. -/
theorem not_isWalrasianEquilibrium_flatPrices :
    ¬ IsWalrasianEquilibrium halfDurable unitEndowment totalUtility flatPrices
      endowmentConsumption := by
  rintro ⟨-, -, hopt⟩
  have hy : (fun t _ => Option.elim t 4 (fun _ => 0) : CommodityBundle 1 1) ∈
      walrasianBudgetSet halfDurable (unitEndowment 0) flatPrices := by
    rw [mem_walrasianBudgetSet]
    refine ⟨fun t l => ?_, ?_⟩
    · cases t <;> simp
    · simp [flatPrices]
      norm_num
  have := hopt 0 _ hy
  simp [totalUtility, endowmentConsumption] at this
  norm_num at this

/-- A bond paying $1$ in the state, at any prices. -/
def bond : Fin 1 → Fin 1 × CommodityPrices 1 1 → ℝ := fun _ _ => 1

/-- The plan consuming $(1, 3/2)$ with no trade in the bond. -/
def noTradePlan : Fin 1 → CollateralPlan 1 1 1 :=
  fun i => ⟨endowmentConsumption i, 0, 0⟩

/-- With the bond priced at $1$, consuming $(1, 3/2)$ without trading the bond is a GEI
equilibrium. -/
theorem isGEIEquilibrium_bond :
    IsGEIEquilibrium halfDurable unitEndowment totalUtility bond durablePrices (fun _ => 1)
      noTradePlan := by
  refine ⟨?_, ?_, fun i => ?_, fun i b hb => ?_⟩
  · exact (isWalrasianEquilibrium_durablePrices).1
  · simp [noTradePlan]
  · refine ⟨fun t l => ?_, le_refl _, le_refl _, ?_, fun s => ?_⟩
    · cases t <;> norm_num [noTradePlan, endowmentConsumption]
    · simp [noTradePlan, durablePrices, endowmentConsumption, unitEndowment, dotProduct]
    · fin_cases s
      simp [noTradePlan, durablePrices, endowmentConsumption, unitEndowment, dotProduct,
        halfDurable]
      norm_num
  · obtain ⟨-, hφ, hψ, h₀, h₁⟩ := hb
    have h₁ := h₁ 0
    simp [durablePrices, unitEndowment, dotProduct, bond, halfDurable] at h₀ h₁
    simp only [totalUtility, noTradePlan, endowmentConsumption]
    simp
    linarith

/-- A security promising $1/2$ in the state. -/
def halfPromise : Fin 1 → Fin 1 × CommodityPrices 1 1 → ℝ := fun _ _ => 1 / 2

/-- Its collateral: $2$ units of the good. -/
def twoUnits : Fin 1 → Fin 1 → ℝ := fun _ _ => 2

/-- At prices $3/2$ and $1$ the collateral is worth $1$ in the state, more than the promise, so
the collateral budget set is the GEI budget set with the promise as the security, cut down by the
collateral requirement. -/
theorem collateralBudgetSet_halfPromise (q : SecurityPrices 1) :
    collateralBudgetSet halfDurable halfPromise twoUnits (unitEndowment 0) durablePrices q =
      {a | a ∈ geiBudgetSet halfDurable halfPromise (unitEndowment 0) durablePrices q.val ∧
        requiredCollateral twoUnits a.sales ≤ a.consumption none} := by
  refine collateralBudgetSet_eq _ _ _ _ _ _ fun j s => ?_
  fin_cases j
  fin_cases s
  simp [securityDelivery, halfPromise, twoUnits, durablePrices, halfDurable, dotProduct]
  norm_num

end DomainsTest.Economics.DurableGoodsEquilibrium
