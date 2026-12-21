/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BayesCorrelatedEquilibriumExpansions
public import MathlibExtTest.GameTheory.BayesCorrelatedEquilibrium
import Mathlib.Tactic.NormNum

/-!
# Tests for Bayes correlated equilibria and expansions

These tests use the investment game of the Bayes correlated equilibrium tests: one player invests
or not, investing pays $1$ in the good state and $-2$ in the bad state, the two states have prior
$1/2$ each, and the player has no information beyond the prior (the null information structure).

* Recommending to invest always in the good state and with probability $1/2$ in the bad state is
  obedient, so a Bayes Nash equilibrium of some expansion of the null information structure
  induces it.
* Recommending to invest always is not obedient, so no Bayes Nash equilibrium of any expansion
  induces it.
* In the expansion in which the player learns the state, investing exactly on learning that the
  state is good is a Bayes Nash equilibrium. It induces the decision rule that invests exactly in
  the good state, which is therefore a Bayes correlated equilibrium.
-/

@[expose] public section

open Finset MathlibExt.GameTheory.BayesCorrelatedEquilibrium
  MathlibExtTest.GameTheory.BayesCorrelatedEquilibrium

namespace MathlibExtTest.GameTheory.BayesCorrelatedEquilibriumExpansions

/-! ### Through the theorem -/

/-- Recommending to invest always in the good state and with probability $1/2$ in the bad state
is induced by a Bayes Nash equilibrium of some expansion of the null information structure. -/
example : ∃ (T₂ : Unit → Type) (_ : ∀ i, Fintype (T₂ i)) (_ : ∀ i, DecidableEq (T₂ i))
    (S' : InformationStructure Unit (fun i => Unit × T₂ i) Bool)
    (β : ∀ i, Unit × T₂ i → Bool → ℝ),
    IsExpansion S' (nullInfo Unit Bool) ∧ IsStrategyProfile (T := fun i => Unit × T₂ i) β ∧
      IsBayesNash investGame S' β ∧ Induces S' (nullInfo Unit Bool) β halfRule :=
  (isBayesCorrelatedEquilibrium_iff_exists_expansion _ _ _).1
    halfRule_isBayesCorrelatedEquilibrium

-- Recommending to invest always is not obedient.
theorem alwaysRule_not_isBayesCorrelatedEquilibrium :
    ¬ IsBayesCorrelatedEquilibrium investGame (nullInfo Unit Bool) alwaysRule := by
  intro h
  have := h () () true false
  rw [invest_obedience_sum, Fintype.sum_bool] at this
  norm_num [investGame, alwaysRule] at this

/-- No Bayes Nash equilibrium of any expansion of the null information structure induces
recommending to invest always. -/
example : ¬ ∃ (T₂ : Unit → Type) (_ : ∀ i, Fintype (T₂ i)) (_ : ∀ i, DecidableEq (T₂ i))
    (S' : InformationStructure Unit (fun i => Unit × T₂ i) Bool)
    (β : ∀ i, Unit × T₂ i → Bool → ℝ),
    IsExpansion S' (nullInfo Unit Bool) ∧ IsStrategyProfile (T := fun i => Unit × T₂ i) β ∧
      IsBayesNash investGame S' β ∧ Induces S' (nullInfo Unit Bool) β alwaysRule :=
  fun h => alwaysRule_not_isBayesCorrelatedEquilibrium
    ((isBayesCorrelatedEquilibrium_iff_exists_expansion _ _ _).2 h)

/-! ### Learning the state -/

-- Sums over the signal profiles of one player with signals `Unit × Bool`.
theorem sum_unit_unitBool (f : (Unit → Unit × Bool) → ℝ) :
    ∑ t, f t = f (fun _ => ((), false)) + f (fun _ => ((), true)) := by
  rw [← (Equiv.funUnique Unit (Unit × Bool)).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_unique, Fintype.sum_bool, add_comm]
  rfl

/-- The information structure in which the player learns the state. -/
noncomputable def stateSignal : InformationStructure Unit (fun _ => Bool) Bool where
  signal θ t := if t () = θ then 1 else 0
  isDistribution_signal θ := by
    refine ⟨fun t => ?_, ?_⟩
    · dsimp only
      split_ifs <;> norm_num
    rw [sum_unit_bool]
    cases θ <;> norm_num

/-- The combination of the null information structure and `stateSignal`: the player's signal is a
pair of her null signal and the state. -/
noncomputable def learnState : InformationStructure Unit (fun _ => Unit × Bool) Bool where
  signal θ t := if (t ()).2 = θ then 1 else 0
  isDistribution_signal θ := by
    refine ⟨fun t => ?_, ?_⟩
    · dsimp only
      split_ifs <;> norm_num
    rw [sum_unit_unitBool]
    cases θ <;> norm_num

/-- Invest exactly on learning that the state is good. -/
def investOnGoodNews : ∀ _ : Unit, Unit × Bool → Bool → ℝ :=
  fun _ p b => if b = p.2 then 1 else 0

/-- Invest exactly in the good state. -/
noncomputable def goodStateRule : DecisionRule Unit (fun _ => Bool) (fun _ => Unit) Bool where
  prob _ θ a := if a () = θ then 1 else 0
  isDistribution_prob _ θ := by
    refine ⟨fun a => ?_, ?_⟩
    · dsimp only
      split_ifs <;> norm_num
    rw [sum_unit_bool]
    cases θ <;> norm_num

-- `learnState` is a combination of the null information structure and `stateSignal`.
theorem learnState_isCombination : IsCombination learnState (nullInfo Unit Bool) stateSignal := by
  refine ⟨fun θ t₁ => ?_, fun θ t₂ => ?_⟩
  · rw [sum_unit_bool]
    cases θ <;> simp [learnState, nullInfo]
  · rw [Fintype.sum_unique]
    simp [learnState, stateSignal]

-- Investing on good news is a behavioral strategy profile.
theorem investOnGoodNews_isStrategyProfile :
    IsStrategyProfile (T := fun _ => Unit × Bool) investOnGoodNews := by
  intro i p
  refine ⟨fun b => ?_, ?_⟩
  · simp only [investOnGoodNews]
    split_ifs <;> norm_num
  · obtain ⟨_, s⟩ := p
    rw [Fintype.sum_bool]
    cases s <;> simp [investOnGoodNews]

-- Investing on good news is a Bayes Nash equilibrium of the investment game under `learnState`.
theorem investOnGoodNews_isBayesNash : IsBayesNash investGame learnState investOnGoodNews := by
  intro i p aᵢ aᵢ' hpos
  obtain ⟨u, s⟩ := p
  have hs : aᵢ = s := by
    by_contra hne
    simp [investOnGoodNews, hne] at hpos
  subst hs
  have he : (univ.erase i : Finset Unit) = ∅ := by
    ext j
    simp [Subsingleton.elim j i]
  simp only [he, prod_empty, mul_one, sum_filter, sum_unit_unitBool, sum_unit_bool,
    Fintype.sum_bool]
  cases i
  cases u
  cases aᵢ <;> cases aᵢ' <;> norm_num [investGame, learnState, Function.update]

-- Investing on good news induces the decision rule that invests exactly in the good state.
theorem investOnGoodNews_induces :
    Induces learnState (nullInfo Unit Bool) investOnGoodNews goodStateRule := by
  intro t₁ θ a _
  simp only [nullInfo, div_one, Fintype.prod_unique, sum_unit_bool]
  cases θ <;> cases h : a () <;> simp [goodStateRule, learnState, investOnGoodNews, h]

/-- Investing exactly in the good state is a Bayes correlated equilibrium, as it is induced by a
Bayes Nash equilibrium of the expansion in which the player learns the state. -/
example : IsBayesCorrelatedEquilibrium investGame (nullInfo Unit Bool) goodStateRule :=
  (isBayesCorrelatedEquilibrium_iff_exists_expansion _ _ _).2
    ⟨fun _ => Bool, inferInstance, inferInstance, learnState, investOnGoodNews,
      ⟨stateSignal, learnState_isCombination⟩, investOnGoodNews_isStrategyProfile,
      investOnGoodNews_isBayesNash, investOnGoodNews_induces⟩

end MathlibExtTest.GameTheory.BayesCorrelatedEquilibriumExpansions
