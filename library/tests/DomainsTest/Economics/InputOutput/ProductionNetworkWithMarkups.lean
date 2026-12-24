/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.InputOutput.ProductionNetworkWithMarkups
import Mathlib.Tactic

/-!
# Tests for production networks with markups

A one-good, one-factor economy uses one unit of the factor per unit of output. Productivity and
factor supply are one, the markup is two, the wage is one, and the good price is two. Producing and
consuming one unit is a competitive equilibrium: factor income and the producer's profit are both
one, so the household spends its income of two on the final good.
-/

namespace DomainsTest.Economics.InputOutput.ProductionNetworkWithMarkups

open Domains.Economics.InputOutput.ProductionNetworkWithMarkups Matrix
open scoped BigOperators

/-- The unique input bundle uses no good and `max y 0` units of the factor. -/
def unitInput (y : ℝ) : Sum Unit Unit → ℝ
  | .inl _ => 0
  | .inr _ => max y 0

/-- A one-good, one-factor constant-returns economy with markup two. -/
noncomputable def oneSector : Economy Unit Unit where
  finalDemand := fun c => c ()
  finalDemand_crs := by
    intro c hc t ht
    simp [smul_eq_mul]
  inputRequirement := fun _ y => {unitInput y}
  inputRequirement_crs := by
    intro i y t hy ht
    rw [Set.image_singleton]
    congr 1
    funext s
    cases s with
    | inl i => simp [unitInput]
    | inr f => simp [unitInput, max_eq_left hy, max_eq_left (mul_nonneg ht hy), smul_eq_mul]
  unitRequirement_nonempty := by
    intro i
    exact Set.singleton_nonempty _
  inputRequirement_nonneg := by
    intro i y hy z hz s
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    cases s <;> simp [unitInput]
  productivity := fun _ => 1
  productivity_pos := fun _ => one_pos
  markup := fun _ => 2
  markup_pos := fun _ => by norm_num
  factorSupply := fun _ => 1
  factorSupply_nonneg := fun _ => zero_le_one

/-- The one-sector unit cost is the factor price. -/
theorem oneSector_unitCost (q : Sum Unit Unit → ℝ) :
    oneSector.unitCost () q = q (.inr ()) := by
  simp [Economy.unitCost, oneSector, unitInput, MathlibExt.Economics.Producer.costFn, dotProduct]

/-- The displayed allocation is cost-minimizing and satisfies markup pricing. -/
theorem oneSector_producer_conditions :
    ∀ i, oneSector.IsCostMinimizing (fun _ => 2) (fun _ => 1) (fun _ => 1)
        (fun _ _ => 0) (fun _ _ => 1) i ∧
      (fun _ => (2 : ℝ)) i = oneSector.markup i *
        oneSector.unitCost i (Economy.extendedPrice (fun _ => 2) (fun _ => 1)) /
          oneSector.productivity i := by
  intro i
  constructor
  · simp [Economy.IsCostMinimizing, Economy.inputBundle, Economy.extendedPrice, oneSector,
      unitInput, dotProduct]
    funext s
    cases s <;> simp [unitInput]
  · cases i
    simp [Economy.unitCost, Economy.extendedPrice, oneSector, unitInput,
      MathlibExt.Economics.Producer.costFn, dotProduct]

/-- The one-good allocation is a competitive equilibrium with markup two. -/
theorem oneSector_competitiveEquilibrium :
    oneSector.IsCompetitiveEquilibrium (fun _ => 2) (fun _ => 1) (fun _ => 1)
    (fun _ => 1) (fun _ _ => 0) (fun _ _ => 1) := by
  refine ⟨fun _ => by norm_num, fun _ => by norm_num, fun _ => ⟨zero_le_one, zero_le_one⟩,
    fun _ _ => le_rfl, fun _ _ => zero_le_one, oneSector_producer_conditions, ?_, ?_, ?_, ?_⟩
  · constructor
    · constructor
      · exact fun _ => zero_le_one
      · simp [Economy.householdIncome, Economy.profit, oneSector, dotProduct]
        norm_num
    · intro c' hc'
      simp only [MathlibExt.Economics.Consumer.budgetSet, Set.mem_ofPred_eq] at hc'
      simp [oneSector, dotProduct] at hc' ⊢
      have := hc'.2
      simp [Economy.householdIncome, Economy.profit] at this
      linarith
  · norm_num [Economy.householdIncome, Economy.profit, oneSector, dotProduct]
  · intro i
    cases i
    simp
  · intro f
    cases f
    simp [oneSector]

/-- The explicit revenue-based input-output matrix for the one-sector economy. -/
noncomputable def oneSectorRevenueInputOutput : Matrix (Sum Unit Unit) (Sum Unit Unit) ℝ
  | .inl _, .inr _ => 1 / 2
  | _, _ => 0

/-- The one-sector revenue-based input-output matrix has the expected two-by-two entries. -/
theorem oneSector_revenueInputOutput :
    revenueInputOutput (I := Unit) (F := Unit) (fun _ => 2) (fun _ => 1)
      (fun _ => 1) (fun _ _ => 0) (fun _ _ => 1) = oneSectorRevenueInputOutput := by
  funext i j
  cases i with
  | inl i =>
      cases i
      cases j with
      | inl j => cases j; norm_num [revenueInputOutput, Economy.extendedPrice,
          Economy.inputBundle, oneSectorRevenueInputOutput]
      | inr f => cases f; norm_num [revenueInputOutput, Economy.extendedPrice,
          Economy.inputBundle, oneSectorRevenueInputOutput]
  | inr f =>
      cases f
      simp [revenueInputOutput, oneSectorRevenueInputOutput]

/-- The explicit revenue-based Leontief inverse for the one-sector economy. -/
noncomputable def oneSectorRevenueLeontief : Matrix (Sum Unit Unit) (Sum Unit Unit) ℝ
  | .inl _, .inl _ => 1
  | .inl _, .inr _ => 1 / 2
  | .inr _, .inl _ => 0
  | .inr _, .inr _ => 1

/-- The one-sector revenue-based Leontief matrix is invertible. -/
theorem oneSector_revenueNet_isUnit :
    IsUnit (1 - revenueInputOutput (I := Unit) (F := Unit) (fun _ => 2) (fun _ => 1)
      (fun _ => 1) (fun _ _ => 0) (fun _ _ => 1)) := by
  rw [oneSector_revenueInputOutput]
  apply isUnit_iff_exists.mpr
  refine ⟨oneSectorRevenueLeontief, ?_, ?_⟩
  · ext i j
    cases i with
    | inl i =>
        cases i
        cases j with
        | inl j => cases j; norm_num [Matrix.mul_apply, oneSectorRevenueInputOutput,
            oneSectorRevenueLeontief]
        | inr f => cases f; norm_num [Matrix.mul_apply, oneSectorRevenueInputOutput,
            oneSectorRevenueLeontief]
    | inr f =>
        cases f
        cases j with
        | inl j => cases j; norm_num [Matrix.mul_apply, oneSectorRevenueInputOutput,
            oneSectorRevenueLeontief]
        | inr f => cases f; norm_num [Matrix.mul_apply, oneSectorRevenueInputOutput,
            oneSectorRevenueLeontief]
  · ext i j
    cases i with
    | inl i =>
        cases i
        cases j with
        | inl j => cases j; norm_num [Matrix.mul_apply, oneSectorRevenueInputOutput,
            oneSectorRevenueLeontief]
        | inr f => cases f; norm_num [Matrix.mul_apply, oneSectorRevenueInputOutput,
            oneSectorRevenueLeontief]
    | inr f =>
        cases f
        cases j with
        | inl j => cases j; norm_num [Matrix.mul_apply, oneSectorRevenueInputOutput,
            oneSectorRevenueLeontief]
        | inr f => cases f; norm_num [Matrix.mul_apply, oneSectorRevenueInputOutput,
            oneSectorRevenueLeontief]

/-- The revenue shares reflect the producer's markup: half of its sales pay the factor. -/
example : revenueInputOutput (I := Unit) (F := Unit) (fun _ => 2) (fun _ => 1)
    (fun _ => 1) (fun _ _ => 0) (fun _ _ => 1) (.inl ()) (.inr ()) = 1 / 2 := by
  rw [oneSector_revenueInputOutput]
  rfl

/-- The explicit cost-based input-output matrix for the one-sector economy. -/
def oneSectorCostInputOutput : Matrix (Sum Unit Unit) (Sum Unit Unit) ℝ
  | .inl _, .inr _ => 1
  | _, _ => 0

/-- The one-sector cost-based input-output matrix assigns the full input cost to the factor. -/
theorem oneSector_costInputOutput :
    costInputOutput oneSector (fun _ => 2) (fun _ => 1) = oneSectorCostInputOutput := by
  funext i j
  cases i with
  | inl i =>
      cases i
      cases j with
      | inl j =>
          cases j
          change logPriceElasticity (oneSector.unitCost ())
            (Economy.extendedPrice (fun _ => 2) (fun _ => 1)) (.inl ()) = 0
          rw [show oneSector.unitCost () = fun q => q (.inr ()) by
            funext q
            exact oneSector_unitCost q]
          simp [logPriceElasticity, logPricePath, Economy.extendedPrice]
      | inr f =>
          cases f
          change logPriceElasticity (oneSector.unitCost ())
            (Economy.extendedPrice (fun _ => 2) (fun _ => 1)) (.inr ()) = 1
          rw [show oneSector.unitCost () = fun q => q (.inr ()) by
            funext q
            exact oneSector_unitCost q]
          simp [logPriceElasticity, logPricePath, Economy.extendedPrice]
  | inr f =>
      cases f
      simp [costInputOutput, oneSectorCostInputOutput]

/-- The one-sector cost-based factor share is one. -/
example : costInputOutput oneSector (fun _ => 2) (fun _ => 1) (.inl ()) (.inr ()) = 1 := by
  rw [oneSector_costInputOutput]
  rfl

/-- The explicit cost-based Leontief inverse for the one-sector economy. -/
def oneSectorCostLeontief : Matrix (Sum Unit Unit) (Sum Unit Unit) ℝ
  | .inl _, .inl _ => 1
  | .inl _, .inr _ => 1
  | .inr _, .inl _ => 0
  | .inr _, .inr _ => 1

/-- The one-sector cost-based Leontief inverse has the expected two-by-two entries. -/
theorem oneSector_costLeontiefInverse :
    costLeontiefInverse oneSector (fun _ => 2) (fun _ => 1) = oneSectorCostLeontief := by
  rw [costLeontiefInverse, oneSector_costInputOutput]
  apply Matrix.inv_eq_left_inv
  ext i j
  cases i with
  | inl i =>
      cases i
      cases j with
      | inl j =>
          cases j
          simp [Matrix.mul_apply, oneSectorCostLeontief, oneSectorCostInputOutput]
      | inr f =>
          cases f
          simp [Matrix.mul_apply, oneSectorCostLeontief, oneSectorCostInputOutput]
  | inr f =>
      cases f
      cases j with
      | inl j =>
          cases j
          simp [Matrix.mul_apply, oneSectorCostLeontief, oneSectorCostInputOutput]
      | inr f =>
          cases f
          simp [Matrix.mul_apply, oneSectorCostLeontief, oneSectorCostInputOutput]

/-- The one-sector cost-based Leontief matrix is invertible. -/
theorem oneSector_costNet_isUnit :
    IsUnit (1 - costInputOutput oneSector (fun _ => 2) (fun _ => 1)) := by
  rw [oneSector_costInputOutput]
  apply isUnit_iff_exists.mpr
  refine ⟨oneSectorCostLeontief, ?_, ?_⟩
  · ext i j
    cases i with
    | inl i =>
        cases i
        cases j with
        | inl j => cases j; simp [Matrix.mul_apply, oneSectorCostInputOutput,
            oneSectorCostLeontief]
        | inr f => cases f; simp [Matrix.mul_apply, oneSectorCostInputOutput,
            oneSectorCostLeontief]
    | inr f =>
        cases f
        cases j with
        | inl j => cases j; simp [Matrix.mul_apply, oneSectorCostInputOutput,
            oneSectorCostLeontief]
        | inr f => cases f; simp [Matrix.mul_apply, oneSectorCostInputOutput,
            oneSectorCostLeontief]
  · ext i j
    cases i with
    | inl i =>
        cases i
        cases j with
        | inl j => cases j; simp [Matrix.mul_apply, oneSectorCostInputOutput,
            oneSectorCostLeontief]
        | inr f => cases f; simp [Matrix.mul_apply, oneSectorCostInputOutput,
            oneSectorCostLeontief]
    | inr f =>
        cases f
        cases j with
        | inl j => cases j; simp [Matrix.mul_apply, oneSectorCostInputOutput,
            oneSectorCostLeontief]
        | inr f => cases f; simp [Matrix.mul_apply, oneSectorCostInputOutput,
            oneSectorCostLeontief]

/-- Both one-sector cost-based Domar weights are one. -/
example : costDomarWeight oneSector (fun _ => 2) (fun _ => 1) (fun _ => 1) = fun _ => 1 := by
  rw [costDomarWeight, oneSector_costLeontiefInverse]
  funext s
  cases s with
  | inl i =>
      cases i
      simp [Matrix.vecMul, finalExpenditureShare, nominalGDP, oneSectorCostLeontief, dotProduct]
  | inr f =>
      cases f
      simp [Matrix.vecMul, finalExpenditureShare, nominalGDP, oneSectorCostLeontief, dotProduct]

/-- The good and factor revenue-based Domar weights are one and one half, respectively. -/
example : revenueDomarWeight oneSector (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) =
    fun s => match s with | .inl _ => 1 | .inr _ => 1 / 2 := by
  funext s
  cases s <;> norm_num [revenueDomarWeight, nominalGDP, oneSector, dotProduct]

/-- The one-sector equilibrium satisfies the regular production-network accounting assumptions. -/
example : oneSector.HasProductionNetworkAccounting (fun _ => 2) (fun _ => 1) (fun _ => 1)
    (fun _ => 1) (fun _ _ => 0) (fun _ _ => 1) := by
  unfold Economy.HasProductionNetworkAccounting
  refine ⟨oneSector_competitiveEquilibrium, ?_, ?_, ?_, oneSector_revenueNet_isUnit,
    oneSector_costNet_isUnit⟩
  · norm_num [nominalGDP, dotProduct]
  · intro i
    cases i
    constructor
    · norm_num
    · norm_num [Economy.inputCost, Economy.extendedPrice, Economy.inputBundle, dotProduct]
  · intro i j
    cases i
    rw [oneSector_costInputOutput]
    cases j with
    | inl j =>
        cases j
        norm_num [oneSectorCostInputOutput, Economy.extendedPrice, Economy.inputBundle,
          Economy.inputCost, dotProduct]
    | inr f =>
        cases f
        norm_num [oneSectorCostInputOutput, Economy.extendedPrice, Economy.inputBundle,
          Economy.inputCost, dotProduct]

/-- The direct revenue-accounting equation has the expected orientation. -/
example : IsRevenueBalanced oneSector (fun _ => 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ _ => 0) (fun _ _ => 1) := by
  unfold IsRevenueBalanced MathlibExt.Economics.InputOutput.IsGrossOutput
  funext s
  cases s with
  | inl i =>
      cases i
      norm_num [revenueDomarWeight, finalExpenditureShare, nominalGDP, revenueInputOutput,
        Economy.extendedPrice, Economy.inputBundle, oneSector, Matrix.mulVec, dotProduct]
  | inr f =>
      cases f
      norm_num [revenueDomarWeight, finalExpenditureShare, nominalGDP, revenueInputOutput,
        Economy.extendedPrice, Economy.inputBundle, oneSector, Matrix.mulVec, dotProduct]

end DomainsTest.Economics.InputOutput.ProductionNetworkWithMarkups
