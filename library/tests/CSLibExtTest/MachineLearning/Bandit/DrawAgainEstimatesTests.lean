/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.DrawAgainEstimates

/-!
# Tests for draw-again estimates

* The count: $K = 0$ for $M = 0$, $K = 1$ for $M = 1$, exact counts for two redraws on two arms,
  and, for $M = 3$ on two arms, the last redraw does not change it.
* Two arms with $p = (1/2, 1/2)$ and $M = 2$: $\mathbb{E}[K \mid I = i] = 3/2$,
  $\mathbb{E}[\hat\ell(i)] = (3/4) \ell_i$, $\mathbb{E}[K] = 3/2$, and for the losses $(1, 1/2)$ the
  bias is $3/16$.
* One redraw, $M = 1$: the estimate has mean $q_i \ell_i$ and the bias is $\sum_i q_i (1 - q_i)
  \ell_i$, for every probability vector $q$ and all losses.
* The point mass at an arm and $M \ge 1$: the estimate of that arm is unbiased, the arm of
  probability $0$ has mean estimate $0$, and $\mathbb{E}[K] = 1$.
* The run: in the first round with two arms and one redraw every outcome has mass $1/4$; with one
  arm, or with no rounds, the tuned bound is $0$; and the tuned bound for two arms.

Assumed hypotheses, as hypotheses of the examples: the cap $M \ge 1$ where it is needed, the bounds
$0 \le \ell_t(i) \le 1$ on the losses for $t < n$ and the condition $M \ge \sqrt{k n/\log k}$ in the
regret examples for arbitrary losses, and, in the example with $M = 1$, a probability vector $q$
(nonnegative, of sum $1$). All other hypotheses of the theorems are proved: the probability vectors
$(1/2, 1/2)$ and $(1, 0)$, $k \ge 1$ through the instance for $k = 1$ and $k = 2$, and the condition
on $M$ for one arm and for no rounds.
-/

namespace CSLibExtTest.DrawAgainEstimates

open Finset Cslib.MachineLearning.Bandit.Adversarial
open Cslib.MachineLearning.Bandit.Adversarial.DrawAgain

/-! ### The count -/

/-- With no redraws the count is `0`. -/
example (i : Fin 3) (x : Fin 0 → Fin 3) : drawCount i 0 x = 0 := rfl

/-- With one redraw the count is `1`, whatever the redraw. -/
example (i : Fin 3) (x : Fin 1 → Fin 3) : drawCount i 1 x = 1 := by
  simp [drawCount]

/-- Exact counts with two redraws on two arms: the arm `0` comes back at the first redraw, at the
second, or not at all, and the count is then capped at `2`. -/
example : drawCount (0 : Fin 2) 2 ![0, 1] = 1 ∧ drawCount (0 : Fin 2) 2 ![1, 0] = 2 ∧
    drawCount (0 : Fin 2) 2 ![1, 1] = 2 := by
  decide

/-- The last of the `M` redraws does not change the count, here for `M = 3` on two arms. -/
example (i a b c c' : Fin 2) : drawCount i 3 ![a, b, c] = drawCount i 3 ![a, b, c'] := by
  revert i a b c c'
  decide

/-- The uniform law on two arms. -/
noncomputable def half : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- The uniform weights are nonnegative. -/
theorem half_nonneg : ∀ i, 0 ≤ half i := fun _ ↦ by norm_num [half]

/-- The uniform weights sum to `1`. -/
theorem sum_half : ∑ i, half i = 1 := by norm_num [half]

/-- Exact numbers for `p = (1/2, 1/2)` and `M = 2`: the mean count given the arm is `3/2`, the mean
estimate is `3/4` of the loss, and the mean count is `3/2`. -/
example (ℓ : Fin 2 → ℝ) (i : Fin 2) :
    ∑ x : Fin 2 → Fin 2, (∏ j, half (x j)) * (drawCount i 2 x : ℝ) = 3 / 2 ∧
    ∑ ω : Fin 2 × (Fin 2 → Fin 2), roundMass half ω * drawEstimate ℓ ω i = 3 / 4 * ℓ i ∧
    ∑ ω : Fin 2 × (Fin 2 → Fin 2), roundMass half ω * (drawCount ω.1 2 ω.2 : ℝ) = 3 / 2 := by
  have h := drawCount_spec half_nonneg sum_half 2 i ℓ
  have hp := (draw_price half_nonneg sum_half 2).2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [h.2.2.1 (by norm_num [half])]
    norm_num [half]
  · rw [h.2.2.2.2.1]
    norm_num [half]
    ring
  · rw [hp]
    norm_num [half]

/-- For `p = (1/2, 1/2)`, `M = 2` and the losses `(1, 1/2)`, the bias is `3/16`. -/
example : ∑ i, half i * (![1, 1 / 2] i - ∑ ω : Fin 2 × (Fin 2 → Fin 2),
    roundMass half ω * drawEstimate ![1, 1 / 2] ω i) = 3 / 16 := by
  simp only [(drawCount_spec half_nonneg sum_half 2 _ _).2.2.2.2.1, Fin.sum_univ_two]
  norm_num [half]

/-! ### One redraw -/

/-- With `M = 1` and a probability vector `q`, the mean estimate of arm `i` is `q_i ℓ_i` and the
bias is `Σ_i q_i (1 - q_i) ℓ_i`. -/
example {k : ℕ} {q : Fin k → ℝ} (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i = 1) (ℓ : Fin k → ℝ) :
    (∀ i, ∑ ω : Fin k × (Fin 1 → Fin k), roundMass q ω * drawEstimate ℓ ω i = q i * ℓ i) ∧
    ∑ i, q i * (ℓ i - ∑ ω : Fin k × (Fin 1 → Fin k), roundMass q ω * drawEstimate ℓ ω i) =
      ∑ i, q i * (1 - q i) * ℓ i := by
  have h : ∀ i, ∑ ω : Fin k × (Fin 1 → Fin k), roundMass q ω * drawEstimate ℓ ω i =
      q i * ℓ i := fun i ↦ by
    rw [(drawCount_spec hq hsum 1 i ℓ).2.2.2.2.1]
    ring
  refine ⟨h, ?_⟩
  simp only [h]
  exact sum_congr rfl fun i _ ↦ by ring

/-! ### A point mass and an arm of probability `0` -/

/-- The point mass at the arm `0` of two arms. -/
noncomputable def atZero : Fin 2 → ℝ := ![1, 0]

/-- The point mass is nonnegative. -/
theorem atZero_nonneg : ∀ i, 0 ≤ atZero i := fun i ↦ by fin_cases i <;> norm_num [atZero]

/-- The point mass sums to `1`. -/
theorem sum_atZero : ∑ i, atZero i = 1 := by norm_num [atZero]

/-- For the point mass at the arm `0` and `M ≥ 1`, the estimate of that arm is unbiased, the
estimate of the arm of probability `0` has mean `0`, and the mean count is `1`. -/
example {M : ℕ} (hM : 1 ≤ M) (ℓ : Fin 2 → ℝ) :
    ∑ ω : Fin 2 × (Fin M → Fin 2), roundMass atZero ω * drawEstimate ℓ ω 0 = ℓ 0 ∧
    ∑ ω : Fin 2 × (Fin M → Fin 2), roundMass atZero ω * drawEstimate ℓ ω 1 = 0 ∧
    ∑ ω : Fin 2 × (Fin M → Fin 2), roundMass atZero ω * (drawCount ω.1 M ω.2 : ℝ) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(drawCount_spec atZero_nonneg sum_atZero M 0 ℓ).2.2.2.2.1]
    simp [atZero, zero_pow (by omega : M ≠ 0)]
  · rw [(drawCount_spec atZero_nonneg sum_atZero M 1 ℓ).2.2.2.2.1]
    simp [atZero]
  · rw [(draw_price atZero_nonneg sum_atZero M).2.1, Fin.sum_univ_two]
    simp [atZero, zero_pow (by omega : M ≠ 0)]

/-! ### The run -/

/-- In the first round, with two arms and one redraw, every outcome has probability `1/4`,
whatever the learning rate and the losses. -/
example (η : ℝ) (ℓ : ℕ → Fin 2 → ℝ) (h : Fin 1 → Fin 2 × (Fin 1 → Fin 2)) :
    runMass η ℓ 1 h = 1 / 4 := by
  simp only [runMass, roundMass, exp3HedgeProb, cumDrawEstimate, Pi.zero_apply, mul_zero,
    Real.exp_zero, Fin.sum_univ_two, Finset.univ_unique, Finset.prod_singleton]
  norm_num

/-- With one arm the tuned bound is `0`: here `log 1 = 0`. -/
example {M : ℕ} (hM : 1 ≤ M) (n : ℕ) (ℓ : ℕ → Fin 1 → ℝ)
    (hℓ : ∀ t < n, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) :
    drawAgainRegret M (√(Real.log 1 / (1 * n))) ℓ n ≤ 0 := by
  have h := drawAgainRegret_tuned hM ℓ hℓ (by simp)
  simpa using h

/-- With no rounds the tuned bound is `0`. -/
example {M : ℕ} (hM : 1 ≤ M) (ℓ : ℕ → Fin 2 → ℝ) :
    drawAgainRegret M (√(Real.log 2 / (2 * (0 : ℕ)))) ℓ 0 ≤ 0 := by
  have h := drawAgainRegret_tuned hM ℓ (n := 0) (fun t ht ↦ absurd ht (by omega)) (by simp)
  simpa using h

/-- Two arms and `n` rounds with losses in `[0, 1]`, `η = √(log 2/(2n))` and a cap
`M ≥ √(2n/log 2)`: the regret is at most `(2 + 1/e) √(2 n log 2)`. -/
example {M n : ℕ} (hM : 1 ≤ M) (ℓ : ℕ → Fin 2 → ℝ) (hℓ : ∀ t < n, ∀ i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1)
    (hMn : √(2 * n / Real.log 2) ≤ M) :
    drawAgainRegret M (√(Real.log 2 / (2 * n))) ℓ n ≤
      (2 + 1 / Real.exp 1) * √(2 * n * Real.log 2) := by
  have h := drawAgainRegret_tuned hM ℓ hℓ (by exact_mod_cast hMn)
  exact_mod_cast h

end CSLibExtTest.DrawAgainEstimates
