/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.OneStateModelError
import Mathlib.Tactic.NormNum

/-!
# Tests for a wrong model at one state

* The countdown with $n = 1$, $\ell = 1$, $\gamma = 1/2$ and $\delta = 1$ has the optimal values
  $4/3$, $2/3$ and $1/3$ at the states $0$, $1$ and $2$.
* For $\delta \ge 0$, the countdown and the countdown with reward $0$ satisfy the hypotheses of the
  bound for a wrong reward with $d(j) = j$ and the return bound $\ell + 1$, and their optimal
  values differ at every state by exactly that bound.
* For $\gamma = 0$ the optimal value of the countdown is $\delta$ at state $0$ and $0$ at the other
  states.
* With $d = 0$ and $\ell = 1$ the bound is $\varepsilon / (1 - \gamma)$; next to it stands the
  stopping test of value iteration, applied to the optimal value of the other process.

The first and third examples assume nothing. The second assumes $\delta \ge 0$ and
$0 \le \gamma < 1$. The fourth assumes two stochastic processes that agree at every state other
than $s_0$, and $0 \le \gamma < 1$.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.OneStateModelError

open Cslib.Algorithms.Lean.MarkovDecision

/-- The countdown with $n = 1$, $\ell = 1$, $\gamma = 1/2$ and $\delta = 1$ has the optimal values
$4/3$, $2/3$ and $1/3$. -/
example :
    optimalValue (countdownMDP 1 1 1) (1 / 2) (countdownMDP_stochastic 1 1 1) (by norm_num)
        (by norm_num) 0 = 4 / 3 ∧
      optimalValue (countdownMDP 1 1 1) (1 / 2) (countdownMDP_stochastic 1 1 1) (by norm_num)
        (by norm_num) 1 = 2 / 3 ∧
      optimalValue (countdownMDP 1 1 1) (1 / 2) (countdownMDP_stochastic 1 1 1) (by norm_num)
        (by norm_num) 2 = 1 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [(optimalValue_countdownMDP 1 1 1 (by norm_num) (by norm_num) _).1]
    norm_num

/-- For $\delta \ge 0$ the countdown and the countdown with reward $0$ differ at every state $j$
by exactly the bound for a wrong reward, $\gamma^j \delta / (1 - \gamma^{\ell + 1})$, whose
hypotheses hold with $d(j) = j$ and the return bound $\ell + 1$. -/
example (n ℓ : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (j : Fin (n + ℓ + 1)) :
    |optimalValue (countdownMDP n ℓ δ) γ (countdownMDP_stochastic n ℓ δ) hγ0 hγ1 j -
        optimalValue (countdownMDP n ℓ 0) γ (countdownMDP_stochastic n ℓ 0) hγ0 hγ1 j| ≤
        γ ^ (j : ℕ) * δ / (1 - γ ^ (ℓ + 1)) ∧
      |optimalValue (countdownMDP n ℓ δ) γ (countdownMDP_stochastic n ℓ δ) hγ0 hγ1 j -
        optimalValue (countdownMDP n ℓ 0) γ (countdownMDP_stochastic n ℓ 0) hγ0 hγ1 j| =
        γ ^ (j : ℕ) * δ / (1 - γ ^ (ℓ + 1)) := by
  have hγℓ : γ ^ (ℓ + 1) < 1 := pow_lt_one₀ hγ0 hγ1 (by omega)
  refine ⟨abs_optimalValue_sub_le_of_reward (s₀ := 0) (d := fun y => (y : ℕ))
    (countdownMDP_stochastic n ℓ δ) (countdownMDP_stochastic n ℓ 0) hγ0 hγ1 rfl ?_ ?_ rfl ?_
    (by omega) ?_ j, ?_⟩
  · intro s hs
    funext a
    simp [countdownMDP, hs]
  · intro a
    simp [countdownMDP, abs_of_nonneg hδ]
  · intro s hs a s' hpos
    have h0 : (s : ℕ) ≠ 0 := fun h => hs (Fin.ext h)
    simp only [countdownMDP, h0, ↓reduceIte] at hpos
    split_ifs at hpos with h
    · omega
    · norm_num at hpos
  · intro a s' hpos
    simp only [countdownMDP, Fin.val_zero, ↓reduceIte] at hpos
    split_ifs at hpos with h
    · omega
    · norm_num at hpos
  · rw [(optimalValue_countdownMDP n ℓ δ hγ0 hγ1 j).1,
      (optimalValue_countdownMDP n ℓ 0 hγ0 hγ1 j).1, mul_zero, zero_div, sub_zero]
    exact abs_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg hγ0 _) hδ) (by linarith))

/-- For $\gamma = 0$ the optimal value of the countdown is $\delta$ at state $0$ and $0$ at the
other states. -/
example (n ℓ : ℕ) (δ : ℝ) (j : Fin (n + ℓ + 1)) :
    optimalValue (countdownMDP n ℓ δ) 0 (countdownMDP_stochastic n ℓ δ) le_rfl one_pos j =
      if (j : ℕ) = 0 then δ else 0 := by
  rw [(optimalValue_countdownMDP n ℓ δ le_rfl one_pos j).1]
  split_ifs with h
  · simp [h]
  · simp [zero_pow h]

/-- With $d = 0$ and $\ell = 1$ the bound is $\varepsilon / (1 - \gamma)$; the stopping test of
value iteration, applied to the optimal value of the other process, bounds the largest difference.
-/
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M M' : MDP S A ℝ}
    (hM : M.Stochastic) (hM' : M'.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {s₀ : S}
    (hr : ∀ s, s ≠ s₀ → M.reward s = M'.reward s) (hp : ∀ s, s ≠ s₀ → M.prob s = M'.prob s)
    (s : S) :
    |optimalValue M γ hM hγ0 hγ1 s - optimalValue M' γ hM' hγ0 hγ1 s| ≤
        |bellman M γ (optimalValue M' γ hM' hγ0 hγ1) s₀ - optimalValue M' γ hM' hγ0 hγ1 s₀| /
          (1 - γ) ∧
      dist (optimalValue M' γ hM' hγ0 hγ1) (optimalValue M γ hM hγ0 hγ1) ≤
        dist (optimalValue M' γ hM' hγ0 hγ1) (bellman M γ (optimalValue M' γ hM' hγ0 hγ1)) /
          (1 - γ) := by
  refine ⟨?_, dist_optimalValue_le hM hγ0 hγ1 _⟩
  have h := abs_optimalValue_sub_le_of_eqOn (d := fun _ => 0) (ℓ := 1) hM hM' hγ0 hγ1 hr hp rfl
    (fun _ _ _ _ _ => by omega) le_rfl (fun _ _ _ => by omega) s
  simpa using h

end CSLibExtTest.Algorithms.Lean.MDP.OneStateModelError
