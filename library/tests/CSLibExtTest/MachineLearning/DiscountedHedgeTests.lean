/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.DiscountedHedge

/-!
# Tests for exponential weights with discounted losses

* Two experts, losses $(0, 1)$ then $(1, 0)$, discount $\beta = 1/2$ and step $\eta = 2 \log 3$: the
  weights are $(1/2, 1/2)$ then $(3/4, 1/4)$, and the discounted regret after two rounds is $0$
  against the first expert and $1/2$ against the second; the second is below the bound.
* One expert: with $0 \le \beta < 1$ and the tuned step, the discounted regret is at most $0$.
* No discount ($\beta = 1$): the bound is $\log N / \eta + \eta T / 8$.
-/

open Finset Cslib.MachineLearning.DiscountedHedge

namespace CSLibExtTest.MachineLearning.DiscountedHedge

/-- The losses of the example: `(0, 1)` in round `0`, `(1, 0)` afterwards. -/
noncomputable def alt (t : ℕ) : Fin 2 → ℝ := if t = 0 then ![0, 1] else ![1, 0]

/-- The losses of the example lie in `[0, 1]`. -/
theorem alt_mem (t : ℕ) (i : Fin 2) : 0 ≤ alt t i ∧ alt t i ≤ 1 := by
  unfold alt
  split_ifs <;> fin_cases i <;> norm_num

-- `exp (-(2 log 3 · (1/2))) = 1/3`.
private lemma exp_neg_log_three : Real.exp (-(2 * Real.log 3 * (1 / 2))) = 1 / 3 := by
  rw [show -(2 * Real.log 3 * (1 / 2)) = -Real.log 3 by ring, Real.exp_neg,
    Real.exp_log (by norm_num), one_div]

/-- **Two rounds.** The weights of the first round are $(1/2, 1/2)$ and those of the second
$(3/4, 1/4)$. -/
theorem weights_two_rounds :
    weight (1 / 2) (2 * Real.log 3) alt 0 0 = 1 / 2 ∧
      weight (1 / 2) (2 * Real.log 3) alt 1 0 = 3 / 4 ∧
      weight (1 / 2) (2 * Real.log 3) alt 1 1 = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [weight]
  · simp only [weight, Fin.sum_univ_two, sum_range_one, alt, ↓reduceIte]
    norm_num
    rw [exp_neg_log_three]
    norm_num
  · simp only [weight, Fin.sum_univ_two, sum_range_one, alt, ↓reduceIte]
    norm_num
    rw [exp_neg_log_three]
    norm_num

/-- **Discounted regret after two rounds.** Against the first expert it is
$\frac12 (\frac12 - 0) + (\frac34 - 1) = 0$, against the second
$\frac12 (\frac12 - 1) + (\frac34 - 0) = \frac12$; the second is below the bound
$\frac{\log 2}{2 \log 3} + \frac{2 \log 3}{8} \cdot \frac32$. -/
theorem regret_two_rounds :
    regret (1 / 2) (2 * Real.log 3) alt 2 0 = 0 ∧
      regret (1 / 2) (2 * Real.log 3) alt 2 1 = 1 / 2 ∧
      regret (1 / 2) (2 * Real.log 3) alt 2 1 ≤
        Real.log 2 / (2 * Real.log 3) + 2 * Real.log 3 / 8 * (3 / 2) := by
  obtain ⟨w00, w10, w11⟩ := weights_two_rounds
  have w01 : weight (1 / 2) (2 * Real.log 3) alt 0 1 = 1 / 2 := by
    simp [weight]
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hb := discounted_hedge_regret (N := 2) (β := 1 / 2) (η := 2 * Real.log 3) (by norm_num)
    (by norm_num) (by positivity) alt 2 (fun t _ => alt_mem t) 1
  have hS : ∑ t ∈ range 2, (1 / 2 : ℝ) ^ (2 - 1 - t) = 3 / 2 := by
    norm_num [sum_range_succ]
  have hr0 : regret (1 / 2) (2 * Real.log 3) alt 2 0 = 0 := by
    simp only [regret, sum_range_succ, sum_range_zero, Fin.sum_univ_two, w00, w01, w10, w11, alt]
    norm_num
  have hr1 : regret (1 / 2) (2 * Real.log 3) alt 2 1 = 1 / 2 := by
    simp only [regret, sum_range_succ, sum_range_zero, Fin.sum_univ_two, w00, w01, w10, w11, alt]
    norm_num
  refine ⟨hr0, hr1, ?_⟩
  rw [hS] at hb
  push_cast at hb
  exact hb

/-- **One expert.** With a single expert, $0 \le \beta < 1$ and the tuned step, the discounted
regret is at most $0$, since the tuned bound is $\sqrt{\log 1 / (2 (1 - \beta))} = 0$. -/
theorem one_expert {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (ℓ : ℕ → Fin 1 → ℝ)
    (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) (T : ℕ) :
    regret β (√(8 * (1 - β) * Real.log 1)) ℓ T 0 ≤ 0 := by
  have h := (discounted_hedge_tuned hβ0 hβ1 ℓ T (fun t _ => hℓ t) 0).2.1
  simpa using h

/-- **No discount.** For $\beta = 1$ the bound is the bound $\log N / \eta + \eta T / 8$ of
exponential weights with a fixed step over $T$ rounds. -/
theorem no_discount {N : ℕ} {η : ℝ} (hη : 0 < η) (ℓ : ℕ → Fin N → ℝ)
    (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) (T : ℕ) (i : Fin N) :
    regret 1 η ℓ T i ≤ Real.log N / η + η * T / 8 := by
  have h := discounted_hedge_regret (by norm_num) le_rfl hη ℓ T (fun t _ => hℓ t) i
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  linarith

end CSLibExtTest.MachineLearning.DiscountedHedge
