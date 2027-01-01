/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.OperationsResearch.Inventory.DistributionFreeNewsvendor
import Mathlib.Tactic.NormNum
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Tests for the worst expected profit over nonnegative demand laws of given mean and deviation

Exact values for a demand of mean $100$ and standard deviation $100$, with the unit cost $1$:

* the worst expected sales are $25$ for an order of $50$ and $75$ for an order of $175$;
* at the price $2$ the worst expected profit over nonnegative demand laws is $0$ for every order
  $0 \le Q \le 100$ and negative for every order $Q > 100$;
* at the price $3/2$ the worst expected profit over nonnegative demand laws is negative for every
  order $Q > 0$;
* at the price $5$ the order $175$ has a larger worst expected profit over nonnegative demand laws
  than every other order $Q \ge 0$;
* the demand that takes the values $0$ and $200$ with probability $1/2$ each, on two outcomes, has
  mean $100$, variance $100^2$ and expected sales $25$ for the order $50$, at least the worst
  expected sales $25$;
* for the mean $100$, the standard deviation $0$ and the order $100$, the law of the attaining
  theorem has expected sales $100$.

The order is arbitrary and nonnegative in the price-$2$ and price-$5$ comparisons, positive in the
price-$3/2$ comparison, and different from $175$ in the price-$5$ strict comparison. The numerical
hypotheses are proved.
-/

namespace DomainsTest.OperationsResearch.Inventory.DistributionFreeNewsvendor

open Domains.OperationsResearch.Inventory.DistributionFreeNewsvendor
open MeasureTheory ProbabilityTheory

/-- With mean and standard deviation $100$, the worst expected sales are $25$ for an order of $50$
and $75$ for an order of $175$. -/
example : worstSales 100 100 50 = 25 ∧ worstSales 100 100 175 = 75 := by
  have h : √((100 : ℝ) ^ 2 + (175 - 100) ^ 2) = 125 := by
    rw [show (100 : ℝ) ^ 2 + (175 - 100) ^ 2 = 125 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  constructor
  · unfold worstSales
    norm_num
  · have hn : ¬(175 : ℝ) ≤ (100 ^ 2 + 100 ^ 2) / (2 * 100) := by norm_num
    unfold worstSales
    simp only [hn, ↓reduceIte]
    rw [h]
    norm_num

/-- With mean and standard deviation $100$, unit cost $1$ and price $2$, the worst expected profit
over nonnegative demand laws is at most $0$ for every order $Q \ge 0$, with equality exactly when
$Q \le 100$. -/
example (Q : ℝ) (hQ : 0 ≤ Q) :
    2 * worstSales 100 100 Q - 1 * Q ≤ 0 ∧ (2 * worstSales 100 100 Q - 1 * Q = 0 ↔ Q ≤ 100) := by
  have h := (robust_order (μ := 100) (σ := 100) (p := 2) (c := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num))
  have h0 := h.1
  have h3 := h.2.2.2 (by norm_num) Q hQ
  simp only [h0] at h3
  norm_num at h3 ⊢
  exact h3

/-- With mean and standard deviation $100$, unit cost $1$ and price $3/2$, the worst expected profit
over nonnegative demand laws is negative for every order $Q > 0$. -/
example (Q : ℝ) (hQ : 0 < Q) : 3 / 2 * worstSales 100 100 Q - 1 * Q < 0 := by
  have h := (robust_order (μ := 100) (σ := 100) (p := 3 / 2) (c := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num))
  have h0 := h.1
  have h1 := h.2.1 (by norm_num) Q hQ
  simp only [h0] at h1
  norm_num at h1 ⊢
  exact h1

/-- With mean and standard deviation $100$, unit cost $1$ and price $5$, every order $Q \ge 0$ other
than $175$ has a smaller worst expected profit over nonnegative demand laws than $175$. -/
example (Q : ℝ) (hQ : 0 ≤ Q) (hne : Q ≠ 175) :
    5 * worstSales 100 100 Q - 1 * Q < 5 * worstSales 100 100 175 - 1 * 175 := by
  have hstar : (100 : ℝ) + 100 / 2 * (√((5 - 1) / 1) - √(1 / (5 - 1))) = 175 := by
    rw [show ((5 : ℝ) - 1) / 1 = 2 ^ 2 by norm_num,
      show (1 : ℝ) / (5 - 1) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      Real.sqrt_sq (by norm_num)]
    norm_num
  have h := (robust_order (μ := 100) (σ := 100) (p := 5) (c := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.1 (by norm_num)
  simp only [hstar] at h
  exact h.2 Q hQ hne

-- The demand `0` or `200`, each with probability `1/2`, on `{false, true}`.
private noncomputable def twoValues (b : Bool) : ℝ := if b then 200 else 0

/-- The demand that takes the values $0$ and $200$ with probability $1/2$ each has mean $100$ and
variance $100^2$; its expected sales for the order $50$ are $25$, and they are at least $S(50)$ by
the lower bound. -/
example : worstSales 100 100 50 ≤
      ∫ b, min 50 (twoValues b)
        ∂(bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) ∧
    ∫ b, min 50 (twoValues b)
      ∂(bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) = 25 := by
  set P := bernoulliMeasure true false (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)
  have hD : MemLp twoValues 2 P := by
    rw [memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable]
    exact integrable_bernoulliMeasure _ _ _ _
  have hmean : P[twoValues] = 100 := by
    rw [integral_bernoulliMeasure]
    norm_num [twoValues]
  have hvar : variance twoValues P = 100 ^ 2 := by
    rw [variance_eq_sub hD, hmean]
    change ∫ b, twoValues b ^ 2 ∂P - 100 ^ 2 = 100 ^ 2
    rw [integral_bernoulliMeasure]
    norm_num [twoValues]
  refine ⟨worstSales_le hD (ae_of_all _ fun b => by cases b <;> norm_num [twoValues])
    (by norm_num) hmean hvar (by norm_num), ?_⟩
  rw [integral_bernoulliMeasure]
  norm_num [twoValues]

/-- For the mean $100$, the standard deviation $0$ and the order $100$, the law of the attaining
theorem has expected sales $100$. -/
example : ∃ a b w : ℝ, 0 ≤ a ∧ a ≤ b ∧ 0 ≤ w ∧ w ≤ 1 ∧ a = b ∧
    ∫ x, min 100 x
        ∂(ENNReal.ofReal (1 - w) • Measure.dirac a + ENNReal.ofReal w • Measure.dirac b) = 100 := by
  obtain ⟨a, b, w, ha, hab, hw0, hw1, h0, hν⟩ :=
    worstSales_attained (μ := 100) (σ := 0) (Q := 100) (by norm_num) (by norm_num)
  have hS : worstSales 100 0 100 = 100 := by
    unfold worstSales
    norm_num
  exact ⟨a, b, w, ha, hab, hw0, hw1, h0 rfl, hν.2.2.2.2.trans hS⟩

end DomainsTest.OperationsResearch.Inventory.DistributionFreeNewsvendor
