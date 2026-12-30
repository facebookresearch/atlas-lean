/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.SoftmaxPolicyGradientReplicator

/-!
# Tests for softmax policy gradient against the replicator equation

* Two actions with payoffs `(1, 0)`, so `Δ = 1`, and `p₀ = 1/10`: the probability of the better
  action reaches `1/2` at time `log 9` under the replicator equation, checked on the explicit run
  with logits `(t - log 9, 0)`, whose log-odds are `t - log 9`, and at time `log 9 + 40/9` under
  the policy gradient, for every run of it.
* The softmax of constant zero logits has derivative zero.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.SoftmaxPolicyGradientReplicator

open Cslib.Algorithms.Lean.MarkovDecision.SoftmaxReplicator Real

/-- The payoffs `(1, 0)`. -/
def q2 : Fin 2 → ℝ := ![1, 0]

/-- The replicator run with logits `(t - log 9, 0)`. -/
noncomputable def yRep (t : ℝ) : Fin 2 → ℝ := ![t - log 9, 0]

theorem softmax_yRep_zero : softmax (yRep 0) 0 = 1 / 10 := by
  rw [softmax, Fin.sum_univ_two]
  simp [yRep, exp_neg, exp_log (by norm_num : (0 : ℝ) < 9)]
  norm_num

theorem log_one_div_nine : log (1 / 9) = -log 9 := by
  rw [one_div, log_inv]

theorem hasDerivAt_yRep (t : ℝ) (a : Fin 2) :
    HasDerivAt (fun s => yRep s a) (q2 a + (fun _ => (0 : ℝ)) t) t := by
  fin_cases a
  · simpa [yRep, q2] using (hasDerivAt_id t).sub_const (log 9)
  · simpa [yRep, q2] using hasDerivAt_const t (0 : ℝ)

example (t : ℝ) : logOdds (softmax (yRep t) 0) = t - log 9 := by
  have h := ((softmax_two_actions_adaptation_time yRep q2 (by norm_num [q2])).1
    ⟨fun _ => 0, hasDerivAt_yRep⟩).1 t
  rw [h, softmax_yRep_zero]
  norm_num [logOdds, Real.logOdds, q2, log_one_div_nine]
  ring

example (t : ℝ) : 1 / 2 ≤ softmax (yRep t) 0 ↔ log 9 ≤ t := by
  have h := ((softmax_two_actions_adaptation_time yRep q2 (by norm_num [q2])).1
    ⟨fun _ => 0, hasDerivAt_yRep⟩).2 (1 / 2) ⟨by norm_num, by norm_num⟩ t
  rw [softmax_yRep_zero] at h
  rw [h]
  norm_num [logOdds, Real.logOdds, q2]
  rw [log_one_div_nine, neg_neg]

example (y : ℝ → Fin 2 → ℝ)
    (hy : ∀ t a, HasDerivAt (fun s => y s a)
      (softmax (y t) a * (q2 a - ∑ b, softmax (y t) b * q2 b)) t)
    (h0 : softmax (y 0) 0 = 1 / 10) (t : ℝ) :
    1 / 2 ≤ softmax (y t) 0 ↔ log 9 + 40 / 9 ≤ t := by
  have h := ((softmax_two_actions_adaptation_time y q2 (by norm_num [q2])).2 hy).2 (1 / 2)
    ⟨by norm_num, by norm_num⟩ t
  rw [h0] at h
  rw [h]
  norm_num [pgClock, logOdds, Real.logOdds, q2]
  constructor <;> intro h <;> linarith [log_one_div_nine]

example (t : ℝ) (a : Fin 2) :
    HasDerivAt (fun s => softmax ((fun _ : ℝ => (0 : Fin 2 → ℝ)) s) a) 0 t := by
  obtain ⟨-, -, h3⟩ := hasDerivAt_softmax_policyGradient_replicator
    (fun _ => (0 : Fin 2 → ℝ)) 0 (fun _ => 1) t fun a => hasDerivAt_const t _
  simpa [sum_softmax] using (h3 fun b => by simp [sum_softmax]).1 a

end CSLibExtTest.Algorithms.Lean.MDP.SoftmaxPolicyGradientReplicator
