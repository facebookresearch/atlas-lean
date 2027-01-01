/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.QBellmanSpan

/-!
# Tests for the span contraction of the Q-form Bellman operator

* Every stochastic MDP satisfies the overlap condition with `α = 1`, so the span of `T Q - T Q'`
  is at most `γ` times that of `Q - Q'`.
* When every transition row is the same law, the condition holds with `α = 0`: `T Q - T Q'` is
  then constant, and the span of the optimal action values is at most that of the reward.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.QBellmanSpan

open Finset Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [Nonempty S] {M : MDP S A ℝ}
  {γ : ℝ}

-- `α = 1` always works: overlaps are nonnegative.
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (Q Q' : S × A → ℝ) :
    univ.sup' univ_nonempty (fun p => qBellman M γ Q p - qBellman M γ Q' p) -
        univ.inf' univ_nonempty (fun p => qBellman M γ Q p - qBellman M γ Q' p) ≤
      γ * (univ.sup' univ_nonempty (fun p => Q p - Q' p) -
        univ.inf' univ_nonempty (fun p => Q p - Q' p)) := by
  have h := (qBellman_span_contraction hM hγ0 (α := 1) fun p q => by
    rw [sub_self]
    exact sum_nonneg fun y _ => le_min (hM.1 _ _ _) (hM.1 _ _ _)).1 Q Q'
  rwa [mul_one] at h

-- Identical rows: `α = 0`, so `T Q - T Q'` has span `0` and `sp Q* ≤ sp r`.
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hrow : ∀ s t a b y, M.prob s a y = M.prob t b y) (Q Q' : S × A → ℝ) :
    univ.sup' univ_nonempty (fun p => qBellman M γ Q p - qBellman M γ Q' p) -
        univ.inf' univ_nonempty (fun p => qBellman M γ Q p - qBellman M γ Q' p) ≤ 0 ∧
      univ.sup' univ_nonempty (optimalQ M γ hM hγ0 hγ1) -
          univ.inf' univ_nonempty (optimalQ M γ hM hγ0 hγ1) ≤
        univ.sup' univ_nonempty (fun p : S × A => M.reward p.1 p.2) -
          univ.inf' univ_nonempty (fun p : S × A => M.reward p.1 p.2) := by
  have hdob : ∀ p q : S × A, 1 - 0 ≤ ∑ y, min (M.prob p.1 p.2 y) (M.prob q.1 q.2 y) := by
    intro p q
    simp_rw [hrow q.1 p.1 q.2 p.2, min_self, hM.2 p.1 p.2, sub_zero, le_refl]
  have h := qBellman_span_contraction hM hγ0 hdob
  refine ⟨by simpa using h.1 Q Q', ?_⟩
  simpa using h.2 hγ1 zero_le_one

end CSLibExtTest.Algorithms.Lean.MDP.QBellmanSpan
