/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The exploration budget of explore-then-commit with two arms

For two arms with suboptimality gap `Δ` and horizon `n`, Lattimore and Szepesvári (*Bandit
Algorithms*, §6.1, Eq. (6.5)) choose the number `m` of explorations of each arm of the
explore-then-commit policy as `max 1 ⌈(4 / Δ²) log (n Δ² / 4)⌉`. This module defines that choice
as a natural number for every natural `n` and real `Δ`, and proves bounds on `m Δ` and on
`n Δ exp (-m Δ² / 4)` for it. It defines no bandit, policy or regret.

## Main results

* `tunedBudget`: the choice `m = max 1 ⌈(4 / Δ²) log (n Δ² / 4)⌉₊`, a natural number.
* `one_le_tunedBudget`: `1 ≤ m`.
* `tunedBudget_mul_le`: for `Δ > 0`, `m Δ ≤ Δ + (4 / Δ) max 0 (log (n Δ² / 4))`.
* `mul_exp_neg_tunedBudget_le`: for `Δ > 0`, `n Δ exp (-m Δ² / 4) ≤ 4 / Δ`.
* `tunedBudget_mul_add_mul_exp_le`: for `Δ > 0`,
  `m Δ + n Δ exp (-m Δ² / 4) ≤ Δ + (4 / Δ) (1 + max 0 (log (n Δ² / 4)))`.
-/

@[expose] public section

namespace Cslib.MachineLearning.ETC

open Real

/-- **Exploration budget of explore-then-commit with two arms.** For a natural number $n$ (the
horizon) and a real number $\Delta$ (the suboptimality gap), the natural number

$$m = \max\{1, \lceil \frac{4}{\Delta^2} \log \frac{n \Delta^2}{4} \rceil_+\},$$

where $\lceil x \rceil_+$ is the least natural number $k$ with $x \le k$ (it is $0$ for
$x \le 0$), $\log$ is the natural logarithm with $\log 0 = 0$, and $4 / \Delta^2 = 0$ for
$\Delta = 0$. For $n = 0$ or $\Delta = 0$ this gives $m = 1$.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401; pages of the authors' online edition,
https://tor-lattimore.com/downloads/book/book.pdf: §6.1, Eq. (6.5), p. 93 (states the choice
$m = \max\{1, \lceil \frac{4}{\Delta^2} \log \frac{n \Delta^2}{4} \rceil\}$ for two arms with gap
$\Delta$ and horizon $n$); here the ceiling is taken in the natural numbers, and the formula is
extended to $n = 0$ and $\Delta = 0$ by the conventions above. -/
noncomputable def tunedBudget (n : ℕ) (Δ : ℝ) : ℕ :=
  max 1 ⌈4 / Δ ^ 2 * log (n * Δ ^ 2 / 4)⌉₊

/-- **The exploration budget is positive.** For every natural number $n$ and real number
$\Delta$, let $m = \max\{1, \lceil \frac{4}{\Delta^2} \log \frac{n \Delta^2}{4} \rceil_+\}$,
where $\lceil x \rceil_+$ is the least natural number $k$ with $x \le k$, $\log$ is the natural
logarithm with $\log 0 = 0$, and $4 / \Delta^2 = 0$ for $\Delta = 0$. Then $1 \le m$.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401; pages of the authors' online edition,
https://tor-lattimore.com/downloads/book/book.pdf: §6.1, Eq. (6.5), p. 93 (states the
choice of $m$ as a maximum with $1$). -/
theorem one_le_tunedBudget (n : ℕ) (Δ : ℝ) : 1 ≤ tunedBudget n Δ :=
  le_max_left _ _

private lemma le_tunedBudget (n : ℕ) (Δ : ℝ) :
    4 / Δ ^ 2 * log (n * Δ ^ 2 / 4) ≤ tunedBudget n Δ := by
  unfold tunedBudget
  calc 4 / Δ ^ 2 * log (n * Δ ^ 2 / 4)
      ≤ (⌈4 / Δ ^ 2 * log (n * Δ ^ 2 / 4)⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ _ := by exact_mod_cast le_max_right _ _

private lemma natCeil_le_max_zero_add_one (x : ℝ) : (⌈x⌉₊ : ℝ) ≤ max 0 x + 1 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [Nat.ceil_eq_zero.2 hx, Nat.cast_zero]
    have := le_max_left (0 : ℝ) x
    linarith
  · rw [max_eq_right hx.le]
    exact (Nat.ceil_lt_add_one hx.le).le

/-- **Exploration term of the tuned budget.** For a natural number $n$ and a real number
$\Delta > 0$, let $m = \max\{1, \lceil \frac{4}{\Delta^2} \log \frac{n \Delta^2}{4} \rceil_+\}$,
where $\lceil x \rceil_+$ is the least natural number $k$ with $x \le k$ and $\log$ is the
natural logarithm with $\log 0 = 0$. Then

$$m \Delta \le \Delta + \frac{4}{\Delta} \max\{0, \log \frac{n \Delta^2}{4}\}.$$

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401; pages of the authors' online edition,
https://tor-lattimore.com/downloads/book/book.pdf: §6.1, Eq. (6.4), p. 93, Eq. (6.5), p. 93,
and Eq. (6.6), p. 93 (state the bound (6.4), the choice (6.5) of $m$ and, for it, the regret
bound (6.6)); the source does not state this inequality separately. -/
theorem tunedBudget_mul_le {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) :
    (tunedBudget n Δ : ℝ) * Δ ≤ Δ + 4 / Δ * max 0 (log (n * Δ ^ 2 / 4)) := by
  have hc : (0 : ℝ) ≤ 4 / Δ ^ 2 := by positivity
  have hm : (tunedBudget n Δ : ℝ) ≤ 1 + 4 / Δ ^ 2 * max 0 (log (n * Δ ^ 2 / 4)) := by
    have h1 := natCeil_le_max_zero_add_one (4 / Δ ^ 2 * log (n * Δ ^ 2 / 4))
    have h2 : max 0 (4 / Δ ^ 2 * log (n * Δ ^ 2 / 4)) =
        4 / Δ ^ 2 * max 0 (log (n * Δ ^ 2 / 4)) := by
      rw [mul_max_of_nonneg _ _ hc, mul_zero]
    have h3 : 0 ≤ 4 / Δ ^ 2 * max 0 (log (n * Δ ^ 2 / 4)) :=
      mul_nonneg hc (le_max_left _ _)
    unfold tunedBudget
    push_cast
    exact max_le (by linarith) (by linarith)
  calc (tunedBudget n Δ : ℝ) * Δ
      ≤ (1 + 4 / Δ ^ 2 * max 0 (log (n * Δ ^ 2 / 4))) * Δ :=
        mul_le_mul_of_nonneg_right hm hΔ.le
    _ = Δ + 4 / Δ * max 0 (log (n * Δ ^ 2 / 4)) := by
        have key : 4 / Δ ^ 2 * Δ = 4 / Δ := by
          rw [pow_two, div_mul_eq_mul_div, mul_div_mul_right _ _ hΔ.ne']
        linear_combination max 0 (log (n * Δ ^ 2 / 4)) * key

/-- **Commitment term of the tuned budget.** For a natural number $n$ and a real number
$\Delta > 0$, let $m = \max\{1, \lceil \frac{4}{\Delta^2} \log \frac{n \Delta^2}{4} \rceil_+\}$,
where $\lceil x \rceil_+$ is the least natural number $k$ with $x \le k$ and $\log$ is the
natural logarithm with $\log 0 = 0$. Then

$$n \Delta \exp(-\frac{m \Delta^2}{4}) \le \frac{4}{\Delta},$$

including the case $n = 0$.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401; pages of the authors' online edition,
https://tor-lattimore.com/downloads/book/book.pdf: §6.1, Eq. (6.4), p. 93, Eq. (6.5), p. 93,
and Eq. (6.6), p. 93 (state the bound (6.4), the choice (6.5) of $m$ and, for it, the regret
bound (6.6)); the source does not state this inequality separately. -/
theorem mul_exp_neg_tunedBudget_le {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) :
    n * Δ * exp (-(tunedBudget n Δ : ℝ) * Δ ^ 2 / 4) ≤ 4 / Δ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul]
    positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hy : 0 < (n : ℝ) * Δ ^ 2 / 4 := by positivity
  have hlog : log (n * Δ ^ 2 / 4) ≤ (tunedBudget n Δ : ℝ) * Δ ^ 2 / 4 := by
    have h := mul_le_mul_of_nonneg_right (le_tunedBudget n Δ)
      (by positivity : (0 : ℝ) ≤ Δ ^ 2 / 4)
    have key : 4 / Δ ^ 2 * (Δ ^ 2 / 4) = 1 := by
      rw [div_mul_div_comm, mul_comm 4 (Δ ^ 2), div_self (by positivity)]
    have e : 4 / Δ ^ 2 * log (n * Δ ^ 2 / 4) * (Δ ^ 2 / 4) = log (n * Δ ^ 2 / 4) := by
      linear_combination log (n * Δ ^ 2 / 4) * key
    have e' : (tunedBudget n Δ : ℝ) * (Δ ^ 2 / 4) = (tunedBudget n Δ : ℝ) * Δ ^ 2 / 4 := by
      ring
    linarith
  have hexp : exp (-(tunedBudget n Δ : ℝ) * Δ ^ 2 / 4) ≤ ((n : ℝ) * Δ ^ 2 / 4)⁻¹ := by
    calc exp (-(tunedBudget n Δ : ℝ) * Δ ^ 2 / 4)
        ≤ exp (-log (n * Δ ^ 2 / 4)) := exp_le_exp.2 (by linarith)
      _ = ((n : ℝ) * Δ ^ 2 / 4)⁻¹ := by rw [exp_neg, exp_log hy]
  calc (n : ℝ) * Δ * exp (-(tunedBudget n Δ : ℝ) * Δ ^ 2 / 4)
      ≤ n * Δ * ((n : ℝ) * Δ ^ 2 / 4)⁻¹ :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 4 / Δ := by
        rw [inv_div, mul_div_assoc', div_eq_div_iff (mul_pos hn' (pow_pos hΔ 2)).ne' hΔ.ne']
        ring

/-- **Exploration and commitment terms of the tuned budget.** For a natural number $n$ and a real
number $\Delta > 0$, let
$m = \max\{1, \lceil \frac{4}{\Delta^2} \log \frac{n \Delta^2}{4} \rceil_+\}$ and
$L = \max\{0, \log \frac{n \Delta^2}{4}\}$, where $\lceil x \rceil_+$ is the least natural number
$k$ with $x \le k$ and $\log$ is the natural logarithm with $\log 0 = 0$. Then

$$m \Delta + n \Delta \exp(-\frac{m \Delta^2}{4}) \le \Delta + \frac{4}{\Delta} (1 + L).$$

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
DOI 10.1017/9781108571401; pages of the authors' online edition,
https://tor-lattimore.com/downloads/book/book.pdf: §6.1, Eq. (6.4), p. 93, Eq. (6.5), p. 93,
and Eq. (6.6), p. 93 (state the bound (6.4), the choice (6.5) of $m$ and, for it, the regret
bound (6.6), the minimum of $n \Delta$ and the right-hand side here); the source does not state
this inequality separately. -/
theorem tunedBudget_mul_add_mul_exp_le {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) :
    (tunedBudget n Δ : ℝ) * Δ + n * Δ * exp (-(tunedBudget n Δ : ℝ) * Δ ^ 2 / 4) ≤
      Δ + 4 / Δ * (1 + max 0 (log (n * Δ ^ 2 / 4))) := by
  have h1 := tunedBudget_mul_le hΔ n
  have h2 := mul_exp_neg_tunedBudget_le hΔ n
  linarith

end Cslib.MachineLearning.ETC
