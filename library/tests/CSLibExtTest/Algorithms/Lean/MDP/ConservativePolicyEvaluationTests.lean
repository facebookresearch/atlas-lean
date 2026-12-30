/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.ConservativePolicyEvaluation
import Mathlib.Algebra.BigOperators.Fin

/-! # Tests for `CSLibExt.Algorithms.Lean.MDP.ConservativePolicyEvaluation` -/

namespace CSLibExtTest.Algorithms.Lean.MDP.ConservativePolicyEvaluation

open Finset Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
  Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticPolicy
  Cslib.Algorithms.Lean.MarkovDecision.ConservativePolicyEvaluation

/-! ### One state and two actions -/

-- One state, two actions with rewards `r₀` and `r₁`, and the only possible transition.
private def M2 (r₀ r₁ : ℝ) : MDP Unit (Fin 2) ℝ := ⟨fun _ a => ![r₀, r₁] a, fun _ _ _ => 1⟩

private theorem M2_stochastic (r₀ r₁ : ℝ) : (M2 r₀ r₁).Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [M2]⟩

-- The policy that always plays the first action, and the uniform policy.
private noncomputable def first : StochasticPolicy Unit (Fin 2) := ofDet fun _ => 0

private noncomputable def unif : StochasticPolicy Unit (Fin 2) :=
  mix (1 / 2) (by norm_num) (by norm_num) (ofDet fun _ => 0) (ofDet fun _ => 1)

private theorem unif_prob (s : Unit) (a : Fin 2) : unif.prob s a = 1 / 2 := by
  fin_cases a <;> norm_num [unif, mix_prob, ofDet_prob]

-- Test section: the χ²-divergence of the first action from the uniform policy is `1`.
example (s : Unit) : chiSq first unif s = 1 := by
  norm_num [chiSq, Fin.sum_univ_two, unif_prob, first, ofDet_prob]

-- Test section: playing the first action against uniform data, the conservative value is
-- `(r₀ - α) / (1 - γ)`.
example (r₀ r₁ α γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : Unit) :
    conservativeValue (M2 r₀ r₁) γ (M2_stochastic r₀ r₁) hγ0 hγ1 first unif α s =
      (r₀ - α) / (1 - γ) := by
  have hc : (fun s => policyReward (M2 r₀ r₁) first s - α * chiSq first unif s) =
      fun _ => r₀ - α := funext fun s => by
    norm_num [policyReward, chiSq, Fin.sum_univ_two, unif_prob, first, ofDet_prob, M2]
  rw [conservativeValue, hc, mrpValue_const]

-- Test section: evaluating the behaviour policy itself, the conservative value is its value.
example (r₀ r₁ α γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    conservativeValue (M2 r₀ r₁) γ (M2_stochastic r₀ r₁) hγ0 hγ1 unif unif α =
      stochValue (M2 r₀ r₁) γ (M2_stochastic r₀ r₁) hγ0 hγ1 unif :=
  (conservativeValue_safe (π := first) (M2_stochastic r₀ r₁) hγ0 hγ1
    (fun s a => by rw [unif_prob]; norm_num) α).1

end CSLibExtTest.Algorithms.Lean.MDP.ConservativePolicyEvaluation
