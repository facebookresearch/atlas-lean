/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sequences that drop by a multiple of their square

A nonnegative real sequence with `s (k + 1) ≤ s k - c (s k)²` for some `c > 0` tends to `0`: as
long as `s k ≥ ε`, each step lowers it by at least `c ε²`. Such inequalities come from Lyapunov
functions that decrease quadratically along the orbits of a discrete-time system.

## Main results

* `tendsto_zero_of_le_sub_mul_sq`: for `c > 0`, a nonnegative sequence with
  `s (k + 1) ≤ s k - c (s k)²` tends to `0`.
-/

@[expose] public section

open Filter
open scoped Topology

/-- **A nonnegative sequence that drops by a multiple of its square tends to zero.** Let $c > 0$
and let $s : \mathbb{N} \to \mathbb{R}$ be a sequence with $s(k) \ge 0$ and
$s(k + 1) \le s(k) - c \, s(k)^2$ for every $k$. Then $s(k)$ tends to $0$.

Source: derived here: as long as $s(k) \ge \varepsilon > 0$, each step lowers $s$ by at least
$c \varepsilon^2$. -/
theorem tendsto_zero_of_le_sub_mul_sq {s : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (h0 : ∀ k, 0 ≤ s k)
    (hs : ∀ k, s (k + 1) ≤ s k - c * s k ^ 2) : Tendsto s atTop (𝓝 0) := by
  have hanti : Antitone s := antitone_nat_of_succ_le fun k => by
    nlinarith [hs k, sq_nonneg (s k)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hex : ∃ N, s N < ε := by
    by_contra hcon
    push Not at hcon
    have hce : 0 < c * ε ^ 2 := by positivity
    have hlin : ∀ k : ℕ, s k ≤ s 0 - k * (c * ε ^ 2) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := hs k
        have h2 : ε ^ 2 ≤ s k ^ 2 := pow_le_pow_left₀ hε.le (hcon k) 2
        push_cast
        nlinarith
    obtain ⟨k, hk⟩ := exists_nat_gt (s 0 / (c * ε ^ 2))
    rw [div_lt_iff₀ hce] at hk
    linarith [hlin k, h0 k]
  obtain ⟨N, hN⟩ := hex
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 k)]
  exact lt_of_le_of_lt (hanti hk) hN
