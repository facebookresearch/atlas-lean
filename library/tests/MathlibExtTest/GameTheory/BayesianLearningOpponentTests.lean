/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BayesianLearningOpponent
import Mathlib.Tactic

/-! Examples for Bayesian prediction of an opponent.

The opponent plays heads (true) or tails (false) in every round. Player 1 has a single
action and gives prior probability $1/3$ to each of three strategies of the opponent: heads in
every round, tails in every round, and heads in even rounds and tails in odd rounds (rounds
counted from $0$). The opponent alternates. Every hypothesis of the theorems used is proved:

* the prediction of heads before the first round is $2/3$, and the prediction of tails before
  the second round is $1/2$;
* after two rounds the posterior on the alternating strategy is $1$, so the expected sum of the
  divergences of the first two predictions is $\ln 3$, the bound for a prior $1/3$. -/

namespace MathlibExtTest.GameTheory.BayesianLearningOpponent

open Finset MathlibExt.GameTheory.BayesianLearningOpponent

noncomputable section

/-- The three strategies: heads, tails, and heads exactly in even rounds. -/
def oppAction : Fin 3 → List (Unit × Bool) → Bool :=
  ![fun _ => true, fun _ => false, fun h => decide (Even h.length)]

/-- The strategies as laws. -/
def opp (k : Fin 3) (h : List (Unit × Bool)) : PMF Bool := PMF.pure (oppAction k h)

/-- The single action of player 1. -/
def own (_ : List (Unit × Bool)) : PMF Unit := PMF.pure ()

/-- The uniform prior on the three strategies. -/
def prior : PMF (Fin 3) :=
  PMF.ofFintype (fun _ => 3⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

theorem prior_apply (k : Fin 3) : (prior k).toReal = 1 / 3 := by
  simp [prior, PMF.ofFintype_apply]

theorem opp_apply (k : Fin 3) (h : List (Unit × Bool)) (b : Bool) :
    (opp k h b).toReal = if b = oppAction k h then 1 else 0 := by
  simp only [opp, PMF.pure_apply]
  split_ifs <;> simp

/-- Before the first round, the prediction of heads is $2/3$. -/
theorem predictive_nil : predictive prior opp [] true = 2 / 3 := by
  simp [predictive, posterior, likelihood, prior_apply, opp_apply, Fin.sum_univ_three,
    oppAction]
  norm_num

/-- After heads, the prediction of tails is $1/2$. -/
theorem predictive_one : predictive prior opp [((), true)] false = 1 / 2 := by
  simp [predictive, posterior, likelihood, prior_apply, opp_apply, Fin.sum_univ_three,
    oppAction]
  norm_num

/-- After two rounds of alternating play, the posterior on the alternating strategy is $1$. -/
theorem expectAfter_two :
    expectAfter own (opp 2) 2 [] (fun h => 1 - posterior prior opp h 2) = 0 := by
  simp [expectAfter, own, opp_apply, posterior, likelihood, prior_apply, Fin.sum_univ_three,
    oppAction]

/-- The expected sum of the divergences of the first two predictions is $\ln 3$. -/
example : ∑ t ∈ range 2, expectAfter own (opp 2) t [] (predictionDivergence prior opp 2) =
    Real.log 3 := by
  have h := (sum_expectAfter_predictionDivergence_eq_iff own prior opp
    (k := 2) (by rw [prior_apply]; norm_num) 2).2 expectAfter_two
  rw [h, prior_apply]
  norm_num

end

end MathlibExtTest.GameTheory.BayesianLearningOpponent
