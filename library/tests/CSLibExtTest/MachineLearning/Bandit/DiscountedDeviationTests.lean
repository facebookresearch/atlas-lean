/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.DiscountedDeviation
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tests for discounted deviations

* With $\gamma = 1/2$, $n_t(\gamma) \le 2$, so with $\eta = 1$ there are at most two slices: for
  $\delta = 2$ the probability is at most $4 e^{-4}$ in every round.
* With $\gamma = 1$, the ordinary count, and $t = 100$ rounds, $\eta = 1$ gives
  $\lfloor \log 100 / \log 2 \rfloor + 1 = 7$ slices: for $\delta = 3$ the probability is at most
  $14 e^{-9}$.

Both examples assume the model: laws on a finite set of states, rewards in $[0, 1]$ and a policy
that looks only at earlier rounds; every other hypothesis is proved.
-/

open Finset Real Cslib.MachineLearning.Bandit.DiscountedDeviation

namespace CSLibExtTest.MachineLearning.Bandit.DiscountedDeviation

variable {α ι : Type*} [Fintype α] [DecidableEq ι] {n : ℕ} {q : Fin n → α → ℝ} {r : α → ι → ℝ}
  {A : ℕ → (Fin n → α) → ι}

-- Discount 1/2: at most two slices in every round.
example (hq0 : ∀ t a, 0 ≤ q t a) (hq1 : ∀ t, ∑ a, q t a = 1)
    (hr : ∀ a i, r a i ∈ Set.Icc (0 : ℝ) 1)
    (hA : ∀ t ω ω', (∀ s : Fin n, (s : ℕ) < t → ω s = ω' s) → A t ω = A t ω') (t : ℕ) (i : ι) :
    ∑ ω : Fin n → α, (∏ s, q s (ω s)) * (if 1 ≤ discountedCount (1 / 2) (fun s => A s ω) t i ∧
        2 * √(discountedCount (1 / 2) (fun s => A s ω) t i) ≤
          |discountedDeviation (1 / 2) q r A ω t i| then 1 else 0) ≤ 4 * exp (-4) := by
  refine (discountedDeviation_prob_le hq0 hq1 hr hA (by norm_num) (by norm_num) t i
    (δ := 2) (η := 1) (by norm_num) (by norm_num)).trans ?_
  have hL : 0 < log (1 + 1 : ℝ) := log_pos (by norm_num)
  have hH := sum_geometric_two_le t
  have hlog : log (discountedHorizon (1 / 2) t) ≤ log (1 + 1) := by
    rcases (sum_nonneg fun s _ => by positivity : (0 : ℝ) ≤ discountedHorizon (1 / 2) t).eq_or_lt
      with h0 | h0
    · rw [show discountedHorizon (1 / 2) t = 0 from h0.symm, log_zero]; exact hL.le
    · exact log_le_log h0 (by unfold discountedHorizon; norm_num at hH ⊢; linarith)
  have hK := Nat.floor_le_one_of_le_one ((div_le_one hL).2 hlog)
  have hK' : (⌊log (discountedHorizon (1 / 2) t) / log (1 + 1)⌋₊ : ℝ) ≤ 1 := by exact_mod_cast hK
  have he : exp (-(2 * 2 ^ 2 / (1 + 1))) = exp (-4) := by norm_num
  rw [he]
  nlinarith [exp_pos (-4)]

-- Discount 1, the ordinary count, over a hundred rounds: seven slices.
example (hq0 : ∀ t a, 0 ≤ q t a) (hq1 : ∀ t, ∑ a, q t a = 1)
    (hr : ∀ a i, r a i ∈ Set.Icc (0 : ℝ) 1)
    (hA : ∀ t ω ω', (∀ s : Fin n, (s : ℕ) < t → ω s = ω' s) → A t ω = A t ω') (i : ι) :
    ∑ ω : Fin n → α, (∏ s, q s (ω s)) * (if 1 ≤ discountedCount 1 (fun s => A s ω) 100 i ∧
        3 * √(discountedCount 1 (fun s => A s ω) 100 i) ≤
          |discountedDeviation 1 q r A ω 100 i| then 1 else 0) ≤ 14 * exp (-9) := by
  refine (discountedDeviation_prob_le hq0 hq1 hr hA (by norm_num) (by norm_num) 100 i
    (δ := 3) (η := 1) (by norm_num) (by norm_num)).trans (le_of_eq ?_)
  have hH : discountedHorizon 1 100 = 100 := by simp [discountedHorizon]
  have hL : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hK : ⌊log (discountedHorizon 1 100) / log (1 + 1)⌋₊ = 6 := by
    rw [hH, show (1 + 1 : ℝ) = 2 by norm_num, Nat.floor_eq_iff (div_nonneg (log_nonneg
      (by norm_num)) hL.le), le_div_iff₀ hL, div_lt_iff₀ hL]
    constructor
    · rw [← log_pow]
      exact log_le_log (by norm_num) (by norm_num)
    · rw [show ((6 : ℕ) + 1 : ℝ) * log 2 = log (2 ^ 7) by rw [log_pow]; push_cast; ring]
      exact log_lt_log (by norm_num) (by norm_num)
  rw [hK]
  norm_num

end CSLibExtTest.MachineLearning.Bandit.DiscountedDeviation
