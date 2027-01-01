/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.TwoBatchLowerBound
import Mathlib.Tactic.NormNum

/-!
# Tests for the regret floor of two-armed bandits played in two batches

* For $\Delta \ge 0$, the policy that skips the first batch and always pulls arm 1 has regret $0$
  under the mean pair $(\Delta, 0)$ and $n\Delta$ under $(0, \Delta)$: the larger of the two
  regrets is needed.
* For $n = 1000$ and every two-batch policy, some gap $\Delta \in (0, 1]$ gives a larger of the two
  mirrored regrets, under $(\Delta, 0)$ and $(0, \Delta)$, at least $100/(8\sqrt e)$.

The second example assumes a measurable function $N$ of the first rewards with values in
$[0, 1000 - t_1 - t_2]$ and $t_1 + t_2 \le 1000$; every other hypothesis is proved.
-/

open MeasureTheory Real Cslib.MachineLearning.Bandit.TwoBatchLowerBound

namespace CSLibExtTest.MachineLearning.Bandit.TwoBatchLowerBound

-- Always arm 1 with no first batch: no regret when arm 1 is better, `n Δ` when arm 2 is better.
example (n : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    twoBatchRegret n 0 0 (fun _ => n) Δ 0 = 0 ∧
      twoBatchRegret n 0 0 (fun _ => n) 0 Δ = n * Δ := by
  constructor
  · simp [twoBatchRegret, max_eq_left hΔ]
    ring
  · simp [twoBatchRegret, max_eq_right hΔ]

-- The power `1000 ^ (2 / 3)` is `100`.
private theorem rpow_thousand : (1000 : ℝ) ^ (2 / 3 : ℝ) = 100 := by
  rw [show (1000 : ℝ) = 10 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

-- For 1000 rounds, some gap in `(0, 1]` gives a regret at least `100 / (8 √e)`.
example {t₁ t₂ : ℕ} (ht : t₁ + t₂ ≤ 1000) (N : (Fin t₁ → ℝ) × (Fin t₂ → ℝ) → ℝ)
    (hNm : Measurable N) (hN : ∀ x, 0 ≤ N x ∧ N x ≤ 1000 - t₁ - t₂) :
    ∃ Δ, 0 < Δ ∧ Δ ≤ 1 ∧ 100 / (8 * √(exp 1)) ≤
      max (twoBatchRegret 1000 t₁ t₂ N Δ 0) (twoBatchRegret 1000 t₁ t₂ N 0 Δ) := by
  obtain ⟨Δ, h0, h1, h⟩ := exists_le_twoBatchRegret (n := 1000) (by norm_num) ht N hNm
    (by simpa using hN)
  refine ⟨Δ, h0, h1, ?_⟩
  simpa [rpow_thousand] using h

end CSLibExtTest.MachineLearning.Bandit.TwoBatchLowerBound
