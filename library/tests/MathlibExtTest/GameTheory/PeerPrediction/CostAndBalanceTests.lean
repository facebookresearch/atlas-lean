/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PeerPrediction.CostAndBalance
public import MathlibExtTest.GameTheory.PeerPrediction.Mechanism
import Mathlib.Tactic

/-! Examples for scaled and balanced peer-prediction payments and uninformative equilibria.

Three raters on a cycle, rater `j` scored against rater `j + 1`, observe the signals of the
symmetric two-state, two-signal model of the peer-prediction tests (likelihood `3/4` of the
signal equal to the state). Every hypothesis of the theorems used is proved.

* Subtracting the score of rater `j + 1` gives payments that add up to `0`, and truthful
  reporting stays a strict Bayes–Nash equilibrium under the logarithmic rule.
* For the cost `1`, a scaled logarithmic payment keeps truthful reporting strict and covers the
  cost.
* Under the logarithmic rule both constant profiles are Bayes–Nash equilibria.
* With three signals the conclusion of the two-signal theorem fails: in a model with two equally
  likely states and likelihoods `(1/2, 49/100, 1/100)` and `(1/10, 1/100, 89/100)`, a peer
  observes the first signal with probability `13/30` after the own first signal and `123/250`
  after the own second signal, and announcing the first signal by everybody is not an
  equilibrium of the logarithmic rule. -/

namespace MathlibExtTest.GameTheory.PeerPrediction.CostAndBalance

open MathlibExt.GameTheory MathlibExt.GameTheory.PeerPrediction
open MathlibExt.GameTheory.PeerPrediction.SignalModel
open MathlibExt.GameTheory.ProperScoring (logRule)
open MathlibExtTest.GameTheory.PeerPrediction.CommonPrior
open MathlibExtTest.GameTheory.PeerPrediction.Mechanism (cycle)

noncomputable section

/-- The rater whose score is subtracted: the next rater on the cycle. -/
def next : Fin 3 → Fin 3 := fun j => j + 1

private theorem next_bijective : Function.Bijective next := by decide

/-- Balanced logarithmic payments on the cycle: truthful reporting is a strict Bayes–Nash
equilibrium and the payments add up to `0` at every profile. -/
theorem balanced_cycle :
    (binary.balancedGame cycle next (logRule (Fin 2))).IsBayesNash truthful ∧
      (∀ (j : Fin 3) (c a : Fin 2), a ≠ c →
        (binary.balancedGame cycle next (logRule (Fin 2))).condInterim
            (Function.update truthful j (fun _ => a)) j c <
          (binary.balancedGame cycle next (logRule (Fin 2))).condInterim truthful j c) ∧
      ∀ θ a : Fin 3 → Fin 2,
        ∑ j, (binary.balancedGame cycle next (logRule (Fin 2))).utility j θ a = 0 := by
  obtain ⟨h1, h2, h3⟩ := binary.isBayesNash_truthful_balancedGame cycle (k := next)
    (by decide) (by decide) (isStrictlyProperOnPositive_logRule (Fin 2))
    binary_stochasticallyRelevant
  exact ⟨h1, h2, h3 next_bijective⟩

/-- A scaled logarithmic payment keeps truthful reporting strict and covers the cost `1`. -/
example : ∃ α β : ℝ, 0 < α ∧
    (binary.game cycle (fun q s => α * logRule (Fin 2) q s + β)).IsBayesNash truthful ∧
    ∀ (j : Fin 3) (c : Fin 2),
      1 ≤ (binary.game cycle (fun q s => α * logRule (Fin 2) q s + β)).condInterim
        truthful j c := by
  obtain ⟨α, β, hα, h1, -, h3, -⟩ := binary.exists_affine_cover_cost cycle
    (isStrictlyProperOnPositive_logRule (Fin 2)) binary_stochasticallyRelevant 1
  exact ⟨α, β, hα, h1, h3⟩

/-- Under the logarithmic rule, both constant profiles are Bayes–Nash equilibria. -/
example (k : Fin 2) : (binary.game cycle (logRule (Fin 2))).IsBayesNash (constant k) :=
  binary.isBayesNash_constant_logRule_of_card_eq_two cycle (by simp) k

/-- A model with two equally likely states and three signals. -/
def threeSignals : SignalModel (Fin 2) (Fin 3) where
  prior _ := 1 / 2
  prior_pos _ := by norm_num
  prior_sum := by norm_num [Fin.sum_univ_two]
  lik ω s := if ω = 0 then ![1 / 2, 49 / 100, 1 / 100] s else ![1 / 10, 1 / 100, 89 / 100] s
  lik_pos ω s := by fin_cases ω <;> fin_cases s <;> norm_num
  lik_sum ω := by fin_cases ω <;> simp [Fin.sum_univ_three] <;> norm_num

private theorem threeSignals_peerPosterior_zero : threeSignals.peerPosterior 0 0 = 13 / 30 := by
  simp [peerPosterior, pairLaw, signalProb, threeSignals, Fin.sum_univ_two]
  norm_num

private theorem threeSignals_peerPosterior_one : threeSignals.peerPosterior 1 0 = 123 / 250 := by
  simp [peerPosterior, pairLaw, signalProb, threeSignals, Fin.sum_univ_two]
  norm_num

/-- With three signals, a peer can observe a signal more often after another own signal. -/
example : threeSignals.peerPosterior 0 0 < threeSignals.peerPosterior 1 0 := by
  rw [threeSignals_peerPosterior_zero, threeSignals_peerPosterior_one]
  norm_num

/-- With three signals, everybody announcing the first signal is not an equilibrium of the
logarithmic rule. -/
example : ¬ (threeSignals.game cycle (logRule (Fin 3))).IsBayesNash (constant 0) := by
  rw [threeSignals.isBayesNash_constant_iff cycle]
  intro h
  have h1 := h 1
  simp only [payment, logRule, threeSignals_peerPosterior_zero,
    threeSignals_peerPosterior_one] at h1
  have := Real.log_lt_log (by norm_num) (show (13 / 30 : ℝ) < 123 / 250 by norm_num)
  linarith

end

end MathlibExtTest.GameTheory.PeerPrediction.CostAndBalance
