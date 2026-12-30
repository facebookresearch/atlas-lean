/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.BestOfN

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The win rate of the best-of-n policy

Let a response $Z$ be drawn from the best-of-$n$ policy of a reference distribution $\pi$ and a
reward $r$, and a response $Z'$ independently from $\pi$. The probability that $Z'$ is ranked
below $Z$ is less than $n/(n+1)$, and the probability that $Z'$ is ranked at most $Z$ is more than
$n/(n+1)$, for the ranking by reward with ties broken by the order of the responses. The same holds
for the reward alone: $r(Z') < r(Z)$ has probability less than $n/(n+1)$ and $r(Z') \le r(Z)$ more.

## Main results

* `winProb_bestOfN_lt`: the two bounds for the tie-broken ranking.
* `rewardWinProb_bestOfN_lt`: the two bounds for the reward.

## Implementation notes

The probabilities are the finite sums $\sum_{y, y'} q(y) \pi(y')$ over the pairs in the event,
with $q$ the best-of-$n$ probabilities. With $F$ and $F^-$ as in the law of the best-of-$n$ policy,
$q(y) = F(y)^n - F^-(y)^n$, and the two probabilities are $\sum_y q(y) F^-(y)$ and
$\sum_y q(y) F(y)$. They are lower and upper sums of $\int_0^1 x \, d(x^n) = n/(n+1)$: for
$0 \le b \le a$, $(a^n - b^n) b \le \frac{n}{n+1}(a^{n+1} - b^{n+1}) \le (a^n - b^n) a$, strictly
when $b < a$, by the tangent-line inequality for $x \mapsto x^{n+1}$. The upper and lower sums of
$\frac{n}{n+1} x^{n+1}$ add up to $\frac{n}{n+1}$ because the best-of-$(n+1)$ probabilities
$F(y)^{n+1} - F^-(y)^{n+1}$ sum to $1$. Some response has positive probability, which makes both
bounds strict.
-/

@[expose] public section

namespace Cslib.MachineLearning.BestOfN

open Finset

variable {Y : Type*}

/-! ### The tangent-line inequality -/

-- The tangent-line inequality for `x ↦ x ^ (n + 1)` on `[0, ∞)`, strict away from the point
-- of tangency.
private theorem pow_succ_tangent_lt {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ≠ y) : y ^ (n + 1) + (n + 1) * y ^ n * (x - y) < x ^ (n + 1) := by
  rcases hy.eq_or_lt with rfl | hy
  · have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm hxy)
    rw [zero_pow (by omega), zero_pow (by omega)]
    simpa using pow_pos hx' (n + 1)
  · set s := x / y - 1 with hs
    have hs1 : -1 ≤ s := by rw [hs]; linarith [div_nonneg hx hy.le]
    have hs0 : s ≠ 0 := by
      rw [hs, sub_ne_zero, Ne, div_eq_one_iff_eq hy.ne']
      exact hxy
    have hp : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith [(Nat.one_le_cast (α := ℝ)).2 hn]
    have h := one_add_mul_self_lt_rpow_one_add hs1 hs0 hp
    rw [Real.rpow_natCast, hs, add_sub_cancel, div_pow] at h
    have hyn : 0 < y ^ (n + 1) := pow_pos hy _
    rw [lt_div_iff₀ hyn] at h
    have e : (1 + ((n + 1 : ℕ) : ℝ) * (x / y - 1)) * y ^ (n + 1) =
        y ^ (n + 1) + (n + 1) * y ^ n * (x - y) := by
      rw [pow_succ]
      field_simp
      push_cast
      ring
    linarith

private theorem pow_succ_tangent_le {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y ^ (n + 1) + (n + 1) * y ^ n * (x - y) ≤ x ^ (n + 1) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · exact (pow_succ_tangent_lt hn hx hy hxy).le

-- The lower sum: `(a ^ n - b ^ n) b ≤ n / (n + 1) (a ^ (n + 1) - b ^ (n + 1))`.
private theorem lower_le {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    (a ^ n - b ^ n) * b ≤ n / (n + 1) * (a ^ (n + 1) - b ^ (n + 1)) := by
  have T := pow_succ_tangent_le hn hb (hb.trans hba)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rw [pow_succ a n, pow_succ b n] at *
  nlinarith [T]

private theorem lower_lt {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    (a ^ n - b ^ n) * b < n / (n + 1) * (a ^ (n + 1) - b ^ (n + 1)) := by
  have T := pow_succ_tangent_lt hn hb (hb.trans hba.le) hba.ne
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  rw [pow_succ a n, pow_succ b n] at *
  nlinarith [T]

-- The upper sum: `n / (n + 1) (a ^ (n + 1) - b ^ (n + 1)) ≤ (a ^ n - b ^ n) a`.
private theorem upper_le {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    n / (n + 1) * (a ^ (n + 1) - b ^ (n + 1)) ≤ (a ^ n - b ^ n) * a := by
  have T := pow_succ_tangent_le hn (hb.trans hba) hb
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rw [pow_succ a n, pow_succ b n] at *
  nlinarith [T]

private theorem upper_lt {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    n / (n + 1) * (a ^ (n + 1) - b ^ (n + 1)) < (a ^ n - b ^ n) * a := by
  have T := pow_succ_tangent_lt hn (hb.trans hba.le) hb hba.ne'
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  rw [pow_succ a n, pow_succ b n] at *
  nlinarith [T]

/-! ### The win rate -/

variable [LinearOrder Y] [Fintype Y]

omit [LinearOrder Y] in
private theorem sum_toReal_eq_one (q : PMF Y) : ∑ y, (q y).toReal = 1 := by
  have h := q.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun y _ => q.apply_ne_top y, h, ENNReal.toReal_one]

private theorem cdfBelow_le_cdf (μ : PMF Y) (r : Y → ℝ) (y : Y) : cdfBelow μ r y ≤ cdf μ r y := by
  rw [cdf_eq_cdfBelow_add]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

-- The best-of-`(n + 1)` probabilities `F ^ (n + 1) - F⁻ ^ (n + 1)` sum to `1`.
private theorem sum_cdf_pow_succ (μ : PMF Y) (r : Y → ℝ) (n : ℕ) :
    ∑ y, (cdf μ r y ^ (n + 1) - cdfBelow μ r y ^ (n + 1)) = 1 := by
  rw [← sum_toReal_eq_one (bestOfN μ r (n + 1))]
  exact sum_congr rfl fun y _ => (toReal_bestOfN μ r y).symm

-- Some response has positive probability, so it is ranked strictly above `F⁻`.
private theorem exists_cdfBelow_lt_cdf (μ : PMF Y) (r : Y → ℝ) :
    ∃ y, cdfBelow μ r y < cdf μ r y := by
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero
    (by rw [sum_toReal_eq_one μ]; exact one_ne_zero : ∑ y, (μ y).toReal ≠ 0)
  refine ⟨y, ?_⟩
  rw [cdf_eq_cdfBelow_add]
  exact lt_add_of_pos_right _ (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hy))

/-- **Win rate of the best-of-n policy.** Let $Y$ be a finite set with a total order $\le$, $\pi$ a
probability mass function on $Y$, $r$ a real reward on $Y$ and $n \ge 1$. Rank responses by reward,
ties broken by $\le$: write $y' \prec y$ when $r(y') < r(y)$, or $r(y') = r(y)$ and $y' < y$, and
$y' \preceq y$ when $y' \prec y$ or $y' = y$. Let $Z$ be drawn from the best-of-$n$ policy, the law
$q$ of the highest-ranked of $n$ independent draws from $\pi$, and $Z'$ independently from $\pi$,
so that $P(Z' \prec Z) = \sum_{y' \prec y} q(y) \pi(y')$ and
$P(Z' \preceq Z) = \sum_{y' \preceq y} q(y) \pi(y')$. Then

$$P(Z' \prec Z) < \frac{n}{n+1} < P(Z' \preceq Z).$$

Source: derived here. -/
theorem winProb_bestOfN_lt (μ : PMF Y) (r : Y → ℝ) {n : ℕ} [NeZero n] :
    ∑ y, ∑ y' with rank r y' < rank r y, (bestOfN μ r n y).toReal * (μ y').toReal <
        n / (n + 1) ∧
      (n : ℝ) / (n + 1) <
        ∑ y, ∑ y' with rank r y' ≤ rank r y, (bestOfN μ r n y).toReal * (μ y').toReal := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hsum : (n : ℝ) / (n + 1) =
      ∑ y, (n : ℝ) / (n + 1) * (cdf μ r y ^ (n + 1) - cdfBelow μ r y ^ (n + 1)) := by
    rw [← mul_sum, sum_cdf_pow_succ, mul_one]
  have hlt : ∀ y, ∑ y' with rank r y' < rank r y, (bestOfN μ r n y).toReal * (μ y').toReal =
      (cdf μ r y ^ n - cdfBelow μ r y ^ n) * cdfBelow μ r y := fun y => by
    rw [← mul_sum, toReal_bestOfN]
    rfl
  have hle : ∀ y, ∑ y' with rank r y' ≤ rank r y, (bestOfN μ r n y).toReal * (μ y').toReal =
      (cdf μ r y ^ n - cdfBelow μ r y ^ n) * cdf μ r y := fun y => by
    rw [← mul_sum, toReal_bestOfN]
    rfl
  obtain ⟨y₀, hy₀⟩ := exists_cdfBelow_lt_cdf μ r
  simp_rw [hlt, hle]
  rw [hsum]
  refine ⟨sum_lt_sum (fun y _ => lower_le hn (cdfBelow_nonneg μ r y) (cdfBelow_le_cdf μ r y))
    ⟨y₀, mem_univ _, lower_lt hn (cdfBelow_nonneg μ r y₀) hy₀⟩,
    sum_lt_sum (fun y _ => upper_le hn (cdfBelow_nonneg μ r y) (cdfBelow_le_cdf μ r y))
    ⟨y₀, mem_univ _, upper_lt hn (cdfBelow_nonneg μ r y₀) hy₀⟩⟩

/-- **Reward win rate of the best-of-n policy.** Let $Y$ be a finite set with a total order $\le$,
$\pi$ a probability mass function on $Y$, $r$ a real reward on $Y$ and $n \ge 1$. Let $Z$ be drawn
from the best-of-$n$ policy, the law $q$ of the highest-ranked of $n$ independent draws from $\pi$
when responses are ranked by reward with ties broken by $\le$, and $Z'$ independently from $\pi$,
so that $P(r(Z') < r(Z)) = \sum_{r(y') < r(y)} q(y) \pi(y')$ and
$P(r(Z') \le r(Z)) = \sum_{r(y') \le r(y)} q(y) \pi(y')$. Then

$$P(r(Z') < r(Z)) < \frac{n}{n+1} < P(r(Z') \le r(Z)).$$

Source: derived here. -/
theorem rewardWinProb_bestOfN_lt (μ : PMF Y) (r : Y → ℝ) {n : ℕ} [NeZero n] :
    ∑ y, ∑ y' with r y' < r y, (bestOfN μ r n y).toReal * (μ y').toReal < n / (n + 1) ∧
      (n : ℝ) / (n + 1) < ∑ y, ∑ y' with r y' ≤ r y, (bestOfN μ r n y).toReal * (μ y').toReal := by
  obtain ⟨h1, h2⟩ := winProb_bestOfN_lt μ r (n := n)
  have hnn : ∀ y y', 0 ≤ (bestOfN μ r n y).toReal * (μ y').toReal := fun _ _ =>
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine ⟨lt_of_le_of_lt (sum_le_sum fun y _ => sum_le_sum_of_subset_of_nonneg ?_
    fun y' _ _ => hnn y y') h1, h2.trans_le (sum_le_sum fun y _ => sum_le_sum_of_subset_of_nonneg ?_
    fun y' _ _ => hnn y y')⟩
  · intro y' h
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
  · intro y' h
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    rcases Prod.Lex.toLex_le_toLex.1 h with h | h
    · exact h.le
    · exact h.1.le

end Cslib.MachineLearning.BestOfN
