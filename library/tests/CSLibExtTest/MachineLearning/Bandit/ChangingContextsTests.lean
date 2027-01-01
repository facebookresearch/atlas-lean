/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.ChangingContexts
import Mathlib.Tactic.NormNum

/-!
# Tests for changing contexts

* `one_round_regret`: with one round the greedy rule has a tie, which counts as the sign `+1`, and
  the regret is `max(θ₂ - θ₁, 0)` for every coin.
* `one_round_values`: with the slopes `1/4` and `1/2` this is the wrong sign and the regret is
  `1/4`; with the slopes `1/2` and `1/4` it is `0`.
* `bound_example`: the bound of the second theorem for the slopes `1/2` and `1/4` and the noise
  scales `1` and `0`.
* `bound_negative`: the bound for the negative slopes `-1` and `-3` and the noise scales `2` and
  `-1`.
* `bound_equal`: with equal slopes the mean regret is at most `0`.
* `plays_constant_rule`: the plays and signed noises of the rule with the constant sign `+1` are a
  bijection of the sequences of coins.
* `constant_context_three`: with a constant context and three rounds, if the first noise is `-1`
  the second arm is played in the last round, and the mean regret is at least `1/4`.
* `no_round`: with no round the regret is `0`.
-/

open Finset Real Cslib.MachineLearning.Bandit.ChangingContexts

namespace CSLibExtTest.MachineLearning.Bandit.ChangingContexts

-- The regret of the single round of a run, for the greedy rule and changing contexts.
theorem one_round_regret (θ σ : Bool → ℝ) (ω : Fin 1 → Bool × Bool) :
    regret greedy θ σ Prod.fst ω = max (θ false - θ true) 0 := by
  simp only [regret, Fin.sum_univ_one, Fin.val_zero]
  rw [obs.eq_1]
  have hg : greedy 0 (fun s : Fin 0 => obs greedy θ σ Prod.fst ω s) = true := by
    simp [greedy, estimate]
  rw [hg]
  simp only [step, coin, show (0 : ℕ) < 1 from one_pos, dite_true]
  rcases Bool.eq_false_or_eq_true (ω ⟨0, one_pos⟩).1 with h | h <;>
    rw [h] <;> simp [sgn] <;> rcases le_total (θ true) (θ false) with h' | h' <;> simp [h']
  linarith

theorem one_round_values (σ : Bool → ℝ) (ω : Fin 1 → Bool × Bool) :
    regret greedy (fun i => if i then 1 / 4 else 1 / 2) σ Prod.fst ω = 1 / 4 ∧
      regret greedy (fun i => if i then 1 / 2 else 1 / 4) σ Prod.fst ω = 0 := by
  rw [one_round_regret, one_round_regret]
  norm_num

theorem bound_example (n : ℕ) :
    (∑ ω : Fin n → Bool × Bool, regret greedy (fun i => if i then 1 / 2 else 1 / 4)
        (fun i => if i then 1 else 0) Prod.fst ω) / 4 ^ n ≤
      4 * |1 / 2 - 1 / 4| / (1 - exp (-(1 / 2 - 1 / 4) ^ 2 / (8 * 1 ^ 2))) := by
  have h := greedy_regret_le (n := n) (θ := fun i => if i then 1 / 2 else 1 / 4)
    (σ := fun i => if i then 1 else 0) (c := 1) one_pos (fun i => by cases i <;> norm_num)
  simpa using h

theorem bound_negative (n : ℕ) :
    (∑ ω : Fin n → Bool × Bool, regret greedy (fun i => if i then -1 else -3)
        (fun i => if i then 2 else -1) Prod.fst ω) / 4 ^ n ≤
      4 * |(-1) - (-3)| / (1 - exp (-((-1) - (-3)) ^ 2 / (8 * 2 ^ 2))) := by
  have h := greedy_regret_le (n := n) (θ := fun i => if i then -1 else -3)
    (σ := fun i => if i then 2 else -1) (c := 2) two_pos (fun i => by cases i <;> norm_num)
  simpa using h

theorem bound_equal (n : ℕ) (σ : Bool → ℝ) (hσ : ∀ i, |σ i| ≤ 1) :
    (∑ ω : Fin n → Bool × Bool, regret greedy (fun _ => 1) σ Prod.fst ω) / 4 ^ n ≤ 0 := by
  have h := greedy_regret_le (n := n) (θ := fun _ => 1) (σ := σ) (c := 1) one_pos hσ
  simpa using h

theorem plays_constant_rule (n : ℕ) (θ σ : Bool → ℝ) :
    Function.Bijective (plays (n := n) (fun _ _ => true) θ σ) :=
  (plays_bijective (fun _ _ => true) θ σ).1

theorem constant_context_three (ω : Fin 3 → Bool × Bool) (hz : (coin ω 0).2 = false) :
    (obs greedy (fun i => if i then 1 / 2 else 1 / 4) (fun i => if i then 1 else 0)
        (fun _ => true) ω 2).1 = false ∧
      (1 : ℝ) / 4 ≤ (∑ ω : Fin 3 → Bool × Bool, regret greedy (fun i => if i then 1 / 2 else 1 / 4)
        (fun i => if i then 1 else 0) (fun _ => true) ω) / 4 ^ 3 := by
  obtain ⟨h1, h2⟩ := constant_context_regret (n := 3)
  refine ⟨h1 ω hz 2 (by norm_num), ?_⟩
  norm_num at h2 ⊢
  linarith

theorem no_round (θ σ : Bool → ℝ) (ω : Fin 0 → Bool × Bool) :
    regret greedy θ σ Prod.fst ω = 0 := by
  simp [regret]

end CSLibExtTest.MachineLearning.Bandit.ChangingContexts
