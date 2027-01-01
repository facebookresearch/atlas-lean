/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Square-root sums weighted by previous totals

Let $z_0, z_1, \ldots$ be real numbers with running totals
$Z_j = \max\{1, \sum_{i<j} z_i\}$, so that $Z_0 = 1$. If every increment lies between $0$ and the
total before it, $0 \le z_k \le Z_k$, then the sum of the first $n$ increments, each divided by
the square root of the total before it, is at most $(\sqrt 2 + 1)\sqrt{Z_n}$
(`Real.sum_div_sqrt_max_one_partialSum_le`). This is the counting estimate behind the regret
bound of UCRL2.
-/

public section

namespace Real

open Finset

-- Past the cutoff, an increment `z ≤ s` raises `(√2 + 1) √s` by at least `z / √s`: squaring
-- reduces this to `z² ≤ s z`, using `(√2 + 1)² = 2 (√2 + 1) + 1`.
private theorem add_div_sqrt_le {s z : ℝ} (hs : 1 ≤ s) (hz0 : 0 ≤ z) (hzs : z ≤ s) :
    (√2 + 1) * √s + z / √s ≤ (√2 + 1) * √(s + z) := by
  have hs0 : 0 < √s := Real.sqrt_pos.2 (by linarith)
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hss : √s * √s = s := Real.mul_self_sqrt (by linarith)
  have hl : 0 ≤ (√2 + 1) * s + z := by
    have := Real.sqrt_nonneg 2
    nlinarith
  have hr : 0 ≤ (√2 + 1) * √(s + z) * √s := by positivity
  have hsq : ((√2 + 1) * s + z) ^ 2 ≤ ((√2 + 1) * √(s + z) * √s) ^ 2 := by
    have e : ((√2 + 1) * √(s + z) * √s) ^ 2 = (√2 + 1) ^ 2 * ((s + z) * s) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      ring
    have hc : (√2 + 1) ^ 2 = 2 * (√2 + 1) + 1 := by nlinarith [h2]
    have hdiff : (2 * (√2 + 1) + 1) * ((s + z) * s) - ((√2 + 1) * s + z) ^ 2 = z * (s - z) := by
      linear_combination (-s ^ 2) * hc
    rw [e, hc]
    nlinarith [mul_nonneg hz0 (sub_nonneg.2 hzs)]
  have key : (√2 + 1) * s + z ≤ (√2 + 1) * √(s + z) * √s := (sq_le_sq₀ hl hr).1 hsq
  refine le_of_mul_le_mul_right ?_ hs0
  have e1 : ((√2 + 1) * √s + z / √s) * √s = (√2 + 1) * s + z := by
    rw [add_mul, div_mul_cancel₀ z hs0.ne', mul_assoc, hss]
  rw [e1]
  exact key

/-- **Square-root bound for increments weighted by previous totals.** Let $z_0, z_1, \ldots$ be
real numbers and, for $j \ge 0$, let $Z_j = \max\{1, \sum_{i<j} z_i\}$ be the total of the
first $j$ of them cut off below at $1$, so that $Z_0 = 1$, and let $n \ge 0$. If
$0 \le z_k \le Z_k$ for every $k < n$, then

$$\sum_{k<n} \frac{z_k}{\sqrt{Z_k}} \le (\sqrt 2 + 1)\sqrt{Z_n}.$$

The denominator uses the total before the increment, and the cutoff at $1$ applies also to the
final total, including when all increments vanish. In the usual numbering $z_1, \ldots, z_n$ of
the increments, $z_k$ here is $z_{k+1}$ there, and $Z_k$ is the total before it in both.
Allowing $n = 0$, where the sum is empty, is introduced here.

Source: [T. Jaksch, R. Ortner and P. Auer, *Near-optimal Regret Bounds for Reinforcement
Learning* (Appendix C.3, Lemma 19 (p. 1594); Section 4.3.3, between (19) and (20)
(p. 1578))][jaksch2010nearoptimal] (not read; unverified). -/
theorem sum_div_sqrt_max_one_partialSum_le (z : ℕ → ℝ) (n : ℕ)
    (h : ∀ k < n, 0 ≤ z k ∧ z k ≤ max 1 (∑ i ∈ range k, z i)) :
    ∑ k ∈ range n, z k / √(max 1 (∑ i ∈ range k, z i)) ≤
      (√2 + 1) * √(max 1 (∑ i ∈ range n, z i)) := by
  -- While the total stays below `1`, every denominator is `1`, so the sum is the total.
  have key : ∀ m ≤ n,
      ((∑ i ∈ range m, z i) < 1 →
        ∑ k ∈ range m, z k / √(max 1 (∑ i ∈ range k, z i)) ≤ ∑ i ∈ range m, z i) ∧
      ∑ k ∈ range m, z k / √(max 1 (∑ i ∈ range k, z i)) ≤
        (√2 + 1) * √(max 1 (∑ i ∈ range m, z i)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [range_zero, sum_empty]
      exact ⟨fun _ => le_rfl, by positivity⟩
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      obtain ⟨hz0, hzle⟩ := h m (by omega)
      simp only [sum_range_succ]
      set S := ∑ i ∈ range m, z i with hS
      set G := ∑ k ∈ range m, z k / √(max 1 (∑ i ∈ range k, z i)) with hG
      by_cases hSm : S < 1
      · have hmax : max 1 S = 1 := max_eq_left hSm.le
        rw [hmax] at hzle
        rw [hmax, Real.sqrt_one, div_one]
        have hGS : G ≤ S := ih1 hSm
        refine ⟨fun _ => by linarith, ?_⟩
        by_cases hS1 : S + z m < 1
        · rw [max_eq_left hS1.le, Real.sqrt_one, mul_one]
          linarith [Real.sqrt_nonneg 2]
        · replace hS1 := not_lt.1 hS1
          rw [max_eq_right hS1]
          -- the crossing step: `1 ≤ S + z m ≤ 2`, so `S + z m ≤ √2 √(S + z m)`
          have hst : √(S + z m) ≤ √2 := Real.sqrt_le_sqrt (by linarith)
          have htt : √(S + z m) * √(S + z m) = S + z m := Real.mul_self_sqrt (by linarith)
          have ht0 : 0 ≤ √(S + z m) := Real.sqrt_nonneg _
          nlinarith [mul_nonneg ht0 (sub_nonneg.2 hst)]
      · replace hSm := not_lt.1 hSm
        have hmax : max 1 S = S := max_eq_right hSm
        rw [hmax] at hzle ih2 ⊢
        rw [max_eq_right (show 1 ≤ S + z m by linarith)]
        refine ⟨fun h' => absurd h' (by linarith), ?_⟩
        calc G + z m / √S ≤ (√2 + 1) * √S + z m / √S := by linarith
          _ ≤ (√2 + 1) * √(S + z m) := add_div_sqrt_le hSm hz0 hzle
  exact (key n le_rfl).2

end Real
