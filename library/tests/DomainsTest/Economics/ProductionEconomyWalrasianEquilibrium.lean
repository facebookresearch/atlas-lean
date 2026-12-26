/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ProductionEconomyWalrasianEquilibrium
import Mathlib.Topology.Bornology.Real

/-!
# Tests for the production economy and Walrasian equilibrium

The test economy has one consumer, no producer and one good: the consumer may consume any real
amount of the good, has utility equal to the amount consumed, and owns one unit. At the price
one, consuming the endowment is a Walrasian equilibrium; the economy is feasible and strictly
feasible, and it is not bounded, since consuming any amount of at most one unit is feasible.
Consuming nothing at the price one is not a Walrasian equilibrium, because the endowment is
affordable and gives more utility. Any specification of an economy has the same Walrasian
equilibria as `walrasianEquilibriumSpecification`, since its field `equilibrium_iff` fixes the
predicate.
-/

namespace DomainsTest.Economics.ProductionEconomyWalrasianEquilibrium

open WantedExt.Economics.ProductionEconomyWalrasianEquilibriumWanted

/-- One consumer, who may consume any real amount of the one good, has utility equal to the
amount consumed and owns one unit; there is no producer. -/
private def oneGoodEconomy : ProductionEconomy 1 0 1 where
  consumer_pos := Nat.one_pos
  X _ := Set.univ
  u _ x := (x 0 : WithBot ℝ)
  e _ _ := 1
  θ _ _ := 0
  θ_nonneg _ _ := le_rfl
  θ_sum j := j.elim0
  Y _ := ∅

private lemma excessDemand_endowment :
    excessDemand oneGoodEconomy (fun _ _ => 1) 0 = 0 := by
  ext k
  simp [excessDemand, oneGoodEconomy]

/-- At the price one, consuming the endowment is a Walrasian equilibrium. -/
example : (walrasianEquilibriumSpecification 1 0 1 oneGoodEconomy).IsWalrasianEquilibrium
    (fun _ => 1) (fun _ _ => 1) 0 := by
  refine ((walrasianEquilibriumSpecification 1 0 1 oneGoodEconomy).equilibrium_iff _ _ _).2
    ⟨fun _ => zero_le_one, fun h => one_ne_zero (congrFun h 0), fun _ => Set.mem_univ _,
      fun _ => ?_, fun _ z _ hz => ?_, fun j => j.elim0, fun j => j.elim0,
      excessDemand_endowment.le, ?_⟩
  · simp [oneGoodEconomy]
  · simp [oneGoodEconomy, dotProduct] at hz ⊢
    exact_mod_cast hz
  · rw [excessDemand_endowment, dotProduct_zero]

/-- The economy is feasible: consuming the endowment lies in the feasible set. -/
example : (walrasianEquilibriumSpecification 1 0 1 oneGoodEconomy).IsFeasible :=
  (walrasianEquilibriumSpecification 1 0 1 oneGoodEconomy).feasible_iff.2
    ⟨(fun _ _ => 1, 0), fun _ => Set.mem_univ _, fun j => j.elim0, excessDemand_endowment.le⟩

/-- The economy is strictly feasible: consuming nothing leaves an excess demand of minus one. -/
example : (walrasianEquilibriumSpecification 1 0 1 oneGoodEconomy).IsStrictlyFeasible :=
  (walrasianEquilibriumSpecification 1 0 1 oneGoodEconomy).strictlyFeasible_iff.2
    ⟨0, 0, fun _ => Set.mem_univ _, fun j => j.elim0, fun _ => by
      simp [excessDemand, oneGoodEconomy]⟩

/-- The economy is not bounded: consuming any amount of at most one unit is feasible, so the
amounts consumed in feasible allocations have no lower bound. -/
example : ¬ (walrasianEquilibriumSpecification 1 0 1 oneGoodEconomy).IsBounded := by
  rw [(walrasianEquilibriumSpecification 1 0 1 oneGoodEconomy).bounded_iff]
  intro h
  obtain ⟨m, hm⟩ := ((h.image_fst.image_eval 0).image_eval 0).bddBelow
  have hmem : ((fun _ _ => min m 0 - 1 : Fin 1 → Fin 1 → ℝ), (0 : Fin 0 → Fin 1 → ℝ)) ∈
      feasibleSet oneGoodEconomy :=
    ⟨fun _ => Set.mem_univ _, fun j => j.elim0, fun _ => by
      simp [excessDemand, oneGoodEconomy]⟩
  have hle : m ≤ min m 0 - 1 := hm ⟨_, ⟨_, ⟨_, hmem, rfl⟩, rfl⟩, rfl⟩
  linarith [min_le_left m 0]

/-- At the price one, consuming nothing is not a Walrasian equilibrium: the endowment is
affordable and gives more utility. -/
example : ¬ (walrasianEquilibriumSpecification 1 0 1 oneGoodEconomy).IsWalrasianEquilibrium
    (fun _ => 1) 0 0 := by
  intro h
  obtain ⟨-, -, -, -, hmax, -⟩ :=
    ((walrasianEquilibriumSpecification 1 0 1 oneGoodEconomy).equilibrium_iff _ _ _).1 h
  have h1 : ((1 : ℝ) : WithBot ℝ) ≤ ((0 : ℝ) : WithBot ℝ) :=
    hmax 0 (fun _ => 1) (Set.mem_univ _) (by simp [oneGoodEconomy])
  exact absurd (WithBot.coe_le_coe.1 h1) (by norm_num)

/-- The field `equilibrium_iff` fixes the predicate: every specification of an economy has the
same Walrasian equilibria as `walrasianEquilibriumSpecification`. -/
example {I J K : ℕ} (E : ProductionEconomy I J K) (S : WalrasianEquilibriumSpecification E) :
    S.IsWalrasianEquilibrium =
      (walrasianEquilibriumSpecification I J K E).IsWalrasianEquilibrium := by
  funext p x y
  exact propext ((S.equilibrium_iff p x y).trans
    ((walrasianEquilibriumSpecification I J K E).equilibrium_iff p x y).symm)

end DomainsTest.Economics.ProductionEconomyWalrasianEquilibrium
