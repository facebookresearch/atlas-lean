/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.EconomyWithCollateralizedSecurities

/-!
# Tests for the economy with collateralized securities

An economy with one future state, one good, one consumer and one security is built from its
primitives: the good is durable, the consumer is endowed with one unit of it at each spot and
values total consumption, and the security promises one unit of account against one unit of the
good as collateral. Its primitive fields, budget sets and equilibria are the given and the
characterized ones. These primitives meet every hypothesis of
`economy_with_collateralized_securities`, and the definition gives the same economy.

In every economy whose durability maps preserve nonnegative bundles, the plan that consumes a
nonnegative endowment and what survives of it, trading no security, is affordable. Selling the
security without holding its collateral is not. `CollateralEconomyData.ofPrimitives` also takes
data that `economy_with_collateralized_securities` excludes, such as zero endowments.
-/

namespace DomainsTest.Economics.EconomyWithCollateralizedSecurities

open WantedExt.Economics

-- The good is durable: all of it survives into the future state.
def durable : Fin 1 → (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) := fun _ => LinearMap.id

-- One unit of the good at each spot.
def unitEndowment : Fin 1 → CommodityBundle 1 1 := fun _ _ _ => 1

-- Total consumption over both spots.
def totalConsumption : Fin 1 → CommodityBundle 1 1 → ℝ := fun _ x => ∑ t, ∑ l, x t l

-- The security promises one unit of account in the future state.
def unitPromise : Fin 1 → Fin 1 × CommodityPrices 1 1 → ℝ := fun _ _ => 1

-- Selling one share of the security requires one unit of the good as collateral.
def unitCollateral : Fin 1 → Fin 1 → ℝ := fun _ _ => 1

theorem continuous_durable : Continuous (fun z : Fin 1 × (Fin 1 → ℝ) => durable z.1 z.2) :=
  continuous_snd

theorem durable_nonneg : ∀ s x, 0 ≤ x → 0 ≤ durable s x := fun _ _ hx => hx

theorem continuous_unitPromise : ∀ j, Continuous (unitPromise j) := fun _ => continuous_const

theorem unitPromise_nonneg : ∀ j s p, 0 ≤ unitPromise j (s, p) := fun _ _ _ => zero_le_one

theorem unitCollateral_nonneg : ∀ j, 0 ≤ unitCollateral j := fun _ _ => zero_le_one

theorem unitEndowment_nonneg_ne_zero : ∀ i, 0 ≤ unitEndowment i ∧ unitEndowment i ≠ 0 :=
  fun _ => ⟨fun _ _ => zero_le_one, fun h => one_ne_zero (congrFun (congrFun h none) 0)⟩

theorem aggregate_pos : ∀ t l, 0 < ((∑ i, unitEndowment i) +
    survivingGoods durable ((∑ i, unitEndowment i) none)) t l := by
  rintro (_ | s) l <;> norm_num [unitEndowment, survivingGoods, durable]

theorem continuousOn_totalConsumption :
    ∀ i, ContinuousOn (totalConsumption i) {x | 0 ≤ x} := fun _ =>
  (continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun l _ =>
    (continuous_apply l).comp (continuous_apply t)).continuousOn

theorem quasiconcaveOn_totalConsumption :
    ∀ i, QuasiconcaveOn ℝ {x | 0 ≤ x} (totalConsumption i) := fun _ =>
  ConcaveOn.quasiconcaveOn ⟨fun x hx y hy a b ha hb _ t l =>
      add_nonneg (mul_nonneg ha (hx t l)) (mul_nonneg hb (hy t l)),
    fun x _ y _ a b _ _ _ => le_of_eq (by
    simp only [totalConsumption, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, Finset.mul_sum])⟩

theorem monotoneOn_totalConsumption : ∀ i, MonotoneOn (totalConsumption i) {x | 0 ≤ x} :=
  fun _ _ _ _ _ hxy => Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun l _ => hxy t l

theorem totalConsumption_lt : ∀ i x y, 0 ≤ x → x ≤ y →
    ((∃ s l, x (some s) l < y (some s) l) ∨
      (∃ l, isPerishable durable l ∧ x none l < y none l)) →
    totalConsumption i x < totalConsumption i y := by
  intro _ x y _ hxy h
  obtain ⟨t, l, hlt⟩ : ∃ t l, x t l < y t l := by
    rcases h with ⟨s, l, h⟩ | ⟨l, -, h⟩
    · exact ⟨some s, l, h⟩
    · exact ⟨none, l, h⟩
  exact Finset.sum_lt_sum (fun t _ => Finset.sum_le_sum fun l _ => hxy t l)
    ⟨t, Finset.mem_univ _, Finset.sum_lt_sum (fun l _ => hxy t l) ⟨l, Finset.mem_univ _, hlt⟩⟩

-- The economy that these primitives determine.
noncomputable def economy : CollateralEconomyData 1 1 1 1 :=
  CollateralEconomyData.ofPrimitives durable unitEndowment totalConsumption unitPromise
    unitCollateral

example : economy.durability = durable ∧ economy.endowment = unitEndowment ∧
    economy.utility = totalConsumption ∧ economy.promise = unitPromise ∧
    economy.collateral = unitCollateral :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example (e₀ : CommodityBundle 1 1) (p : CommodityPrices 1 1) (q : SecurityPrices 1) :
    economy.budgets e₀ p q = collateralBudgetSet durable unitPromise unitCollateral e₀ p q := by
  simp [economy]

example (p : CommodityPrices 1 1) (q : SecurityPrices 1) (a : Fin 1 → CollateralPlan 1 1 1) :
    (p, q, a) ∈ economy.equilibria ↔
      isCollateralEquilibrium durable unitEndowment totalConsumption unitPromise unitCollateral
        p q a := by
  simp [economy]

-- The primitives meet every hypothesis of the definition, which gives the same economy.
example : (economy_with_collateralized_securities 1 1 1 1 le_rfl le_rfl le_rfl durable
    unitEndowment totalConsumption unitPromise unitCollateral continuous_durable durable_nonneg
    continuous_unitPromise unitPromise_nonneg unitCollateral_nonneg unitEndowment_nonneg_ne_zero
    aggregate_pos continuousOn_totalConsumption quasiconcaveOn_totalConsumption
    monotoneOn_totalConsumption totalConsumption_lt).1 = economy :=
  rfl

-- Consume the endowment and what survives of it, and trade no security.
def noTradePlan {S L J : ℕ} (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (e : CommodityBundle S L) : CollateralPlan S L J where
  consumption := e + survivingGoods F (e none)
  purchases := 0
  sales := 0

theorem noTradePlan_mem_collateralBudgetSet {S L J : ℕ}
    (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ)) (A : Fin J → Fin S × CommodityPrices S L → ℝ)
    (c : Fin J → Fin L → ℝ) (hF : ∀ s x, 0 ≤ x → 0 ≤ F s x) (e : CommodityBundle S L)
    (he : 0 ≤ e) (p : CommodityPrices S L) (q : SecurityPrices J) :
    noTradePlan F e ∈ collateralBudgetSet F A c e p q := by
  refine ⟨?_, le_rfl, le_rfl, ?_, ?_, fun s => ?_⟩
  · rintro (_ | s) l
    · simpa [noTradePlan, survivingGoods] using he none l
    · exact add_nonneg (he (some s) l) (hF s _ (he none) l)
  · simp [noTradePlan, survivingGoods]
  · simpa [noTradePlan, survivingGoods, requiredCollateral] using he none
  · simp [noTradePlan, survivingGoods, portfolioDelivery, dotProduct_add]

example (p : CommodityPrices 1 1) (q : SecurityPrices 1) :
    noTradePlan durable (unitEndowment 0) ∈ economy.budgets (unitEndowment 0) p q := by
  rw [economy, CollateralEconomyData.budgets_ofPrimitives]
  exact noTradePlan_mem_collateralBudgetSet durable unitPromise unitCollateral durable_nonneg
    (unitEndowment 0) (unitEndowment_nonneg_ne_zero 0).1 p q

-- `ofPrimitives` takes data that the definition excludes: here every endowment is zero.
example (p : CommodityPrices 1 1) (q : SecurityPrices 1) :
    noTradePlan durable 0 ∈
      (CollateralEconomyData.ofPrimitives durable 0 totalConsumption unitPromise
        unitCollateral).budgets 0 p q := by
  rw [CollateralEconomyData.budgets_ofPrimitives]
  exact noTradePlan_mem_collateralBudgetSet durable unitPromise unitCollateral durable_nonneg 0
    le_rfl p q

-- Selling one share with no consumption leaves its collateral unheld.
example (p : CommodityPrices 1 1) (q : SecurityPrices 1) :
    (⟨0, 0, 1⟩ : CollateralPlan 1 1 1) ∉ economy.budgets (unitEndowment 0) p q := by
  rw [economy, CollateralEconomyData.budgets_ofPrimitives]
  rintro ⟨-, -, -, -, h, -⟩
  have h0 := h 0
  norm_num [requiredCollateral, unitCollateral] at h0

end DomainsTest.Economics.EconomyWithCollateralizedSecurities
