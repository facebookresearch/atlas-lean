/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.TeamContracts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Team contract exercises

The exercises use two worked examples: an additive two-agent team and a deterministic AND team.
The Boolean agent labels `false` and `true` are distinct from either agent's choice of effort.

The deterministic AND technology permits zero marginal success, outside the strictly
positive-marginal case. A positive-cost active agent cannot be induced at zero marginal
success. At all-shirk, neither agent can improve success alone, so no wage can remove that
pure equilibrium in this example.
-/

@[expose] public section

namespace DomainsTest.Economics.TeamContracts

open Domains.Economics.TeamContracts

/-- An additive two-agent technology with weights `1/5`, `1/2` and costs `1/10`, `1/4`. -/
noncomputable def additiveTeam : Model Bool where
  success a := (if a false then 1 / 5 else 0) + (if a true then 1 / 2 else 0)
  success_nonneg a := by
    cases h₀ : a false <;> cases h₁ : a true <;> norm_num [h₀, h₁]
  success_le_one a := by
    cases h₀ : a false <;> cases h₁ : a true <;> norm_num [h₀, h₁]
  cost i := if i then 1 / 4 else 1 / 10
  cost_nonneg i := by cases i <;> norm_num

/-- Compute the two marginal bonuses to hire only the agent labeled `true`. -/
theorem additive_singleton_bonus_solution :
    additiveTeam.marginalBonus id false = 0 ∧
      additiveTeam.marginalBonus id true = 1 / 2 := by
  constructor
  · exact additiveTeam.marginalBonus_of_inactive rfl
  · norm_num [Model.marginalBonus, Model.marginal, additiveTeam, id, Function.update]

private theorem additive_singleton_marginal : additiveTeam.marginal id true = 1 / 2 := by
  norm_num [Model.marginal, additiveTeam, id, Function.update]

/-- Verify that those bonuses support the target and earn the principal `1/4` at unit reward. -/
theorem additive_singleton_nash_and_profit_solution :
    (additiveTeam.game (successOnly (additiveTeam.marginalBonus id))).IsNash id ∧
      additiveTeam.profit 1 (successOnly (additiveTeam.marginalBonus id)) id = 1 / 4 := by
  obtain ⟨hb₀, hb₁⟩ := additive_singleton_bonus_solution
  constructor
  · apply (additiveTeam.isNash_successOnly_iff _ _).2
    intro i
    cases i
    · simp [id, additiveTeam.cost_nonneg false]
    · change (1 / 4 : ℝ) ≤ additiveTeam.marginalBonus id true * additiveTeam.marginal id true
      rw [hb₁, additive_singleton_marginal]
      norm_num
  · rw [Model.profit_successOnly, Fintype.sum_bool, hb₀, hb₁]
    norm_num [additiveTeam, id]

/-- A wage on failure increases the required success wage by at least as much. -/
theorem additive_failure_wage_solution (w : Bool → Bool → ℝ)
    (h : (additiveTeam.game w).IsNash id) : 1 / 2 + w true false ≤ w true true := by
  have hi := (additiveTeam.isNash_iff_marginal w id).1 h true
  change (1 / 4 : ℝ) ≤ (w true true - w true false) * additiveTeam.marginal id true at hi
  rw [additive_singleton_marginal] at hi
  linarith

/-- Apply the additive formula when both agents work: their minimum bonuses exhaust the reward. -/
theorem additive_full_team_profit_solution :
    additiveTeam.profit 1 (successOnly (additiveTeam.marginalBonus fun _ => true))
      (fun _ => true) = 0 := by
  let weight : Bool → ℝ := fun i => if i then 1 / 2 else 1 / 5
  have hadd (a : Bool → Bool) : additiveTeam.success a = ∑ i, if a i then weight i else 0 := by
    simp [additiveTeam, weight, add_comm]
  have hp (i : Bool) : 0 < weight i := by cases i <;> norm_num [weight]
  rw [additiveTeam.profit_marginalBonus_additive weight hadd _ (fun i _ => hp i)]
  norm_num [Fintype.sum_bool, additiveTeam, weight]

/-- An AND technology: success requires both agents to work, each at cost `1/4`. -/
noncomputable def andTeam : Model Bool where
  success a := if a false && a true then 1 else 0
  success_nonneg a := by split <;> norm_num
  success_le_one a := by split <;> norm_num
  cost _ := 1 / 4
  cost_nonneg _ := by norm_num

/-- A single worker is unproductive under AND, so no outcome-only wage supports that target. -/
theorem and_singleton_impossible_solution (w : Bool → Bool → ℝ) :
    ¬ (andTeam.game w).IsNash id := by
  apply andTeam.not_isNash_of_zero_marginal (i := true) rfl
  · norm_num [Model.marginal, andTeam, id, Function.update]
  · norm_num [andTeam]

/-- No unilateral action changes success at all-shirk, so this equilibrium survives every wage. -/
theorem and_allShirk_nash_solution (w : Bool → Bool → ℝ) :
    (andTeam.game w).IsNash (fun _ => false) := by
  refine (andTeam.isNash_iff_marginal w _).2 fun i => ?_
  cases i <;> norm_num [Model.marginal, andTeam, Function.update]

/-- At a quarter per success per agent and unit reward, the principal favors all-work. -/
theorem and_allWork_favored_solution :
    andTeam.PrincipalFavored 1 (successOnly fun _ => 1 / 4) (fun _ => true) := by
  have hprofit (a : Bool → Bool) :
      andTeam.profit 1 (successOnly fun _ => 1 / 4) a = andTeam.success a * (1 / 2) := by
    rw [Model.profit_successOnly, Fintype.sum_bool]
    norm_num
  constructor
  · refine (andTeam.isNash_successOnly_iff _ _).2 fun i => ?_
    cases i <;> norm_num [Model.marginal, andTeam, Function.update]
  · intro a _
    rw [hprofit, hprofit]
    change andTeam.success a * (1 / 2) ≤ (1 : ℝ) * (1 / 2)
    exact mul_le_mul_of_nonneg_right (andTeam.success_le_one a) (by norm_num)

/-- Even with free choice of the wages, the principal cannot make every pure equilibrium
have all agents work: all-shirk is a distinct equilibrium under every contract. -/
theorem and_not_allEquilibria_work_solution (w : Bool → Bool → ℝ) :
    ¬ (∀ a, (andTeam.game w).IsNash a → a = (fun _ => true)) := by
  intro h
  have hne := congrFun (h _ (and_allShirk_nash_solution w)) false
  cases hne

/-- If effort is free, the zero-marginal singleton instead has a zero-payment equilibrium. -/
theorem and_free_singleton_solution :
    let freeTeam : Model Bool :=
      { andTeam with cost := fun _ => 0, cost_nonneg := fun _ => le_rfl }
    (freeTeam.game (successOnly (freeTeam.marginalBonus id))).IsNash id ∧
      freeTeam.marginalBonus id true = 0 := by
  dsimp only
  constructor
  · apply Model.marginalBonus_isNash
    exact fun _ _ => Or.inr rfl
  · simp [Model.marginalBonus]

private theorem and_lowBonus_nash_iff (a : Bool → Bool) :
    (andTeam.game (successOnly fun _ => 1 / 8)).IsNash a ↔ a = (fun _ => false) := by
  constructor
  · intro h
    funext i
    cases hi : a i
    · rfl
    · have hh := (andTeam.isNash_successOnly_iff _ a).1 h i
      have hcost : andTeam.cost i = (1 / 4 : ℝ) := rfl
      have hc : (1 / 4 : ℝ) ≤ (1 / 8 : ℝ) * andTeam.marginal a i := by
        simpa only [hi, ↓reduceIte, hcost] using hh
      have hm : andTeam.marginal a i ≤ 1 :=
        (sub_le_self _ (andTeam.success_nonneg (Function.update a i false))).trans
          (andTeam.success_le_one (Function.update a i true))
      exfalso
      linarith
  · rintro rfl
    exact and_allShirk_nash_solution _

/-- With only an eighth per success per worker, all-shirk is the unique pure Nash equilibrium,
so it is principal-favored despite the higher payoff available at a non-equilibrium profile. -/
theorem and_lowBonus_allShirk_favored_solution :
    andTeam.PrincipalFavored 1 (successOnly fun _ => 1 / 8) (fun _ => false) := by
  refine ⟨and_allShirk_nash_solution _, ?_⟩
  intro a ha
  rw [(and_lowBonus_nash_iff a).1 ha]

/-- All-work maximizes the principal's payoff at this contract over unrestricted profiles,
but is not principal-favored: the bonus does not cover the cost of effort. -/
theorem and_lowBonus_allWork_not_favored_solution :
    andTeam.profit 1 (successOnly fun _ => 1 / 8) (fun _ => true) = 3 / 4 ∧
      (∀ a, andTeam.profit 1 (successOnly fun _ => 1 / 8) a ≤ 3 / 4) ∧
      ¬ andTeam.PrincipalFavored 1 (successOnly fun _ => 1 / 8) (fun _ => true) := by
  have hprofit (a : Bool → Bool) :
      andTeam.profit 1 (successOnly fun _ => 1 / 8) a = andTeam.success a * (3 / 4) := by
    rw [Model.profit_successOnly, Fintype.sum_bool]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hprofit]
    norm_num [andTeam]
  · intro a
    rw [hprofit]
    calc
      _ ≤ 1 * (3 / 4 : ℝ) := mul_le_mul_of_nonneg_right (andTeam.success_le_one a) (by norm_num)
      _ = _ := one_mul _
  · intro h
    have hne := congrFun ((and_lowBonus_nash_iff _).1 h.1) false
    cases hne

end DomainsTest.Economics.TeamContracts
