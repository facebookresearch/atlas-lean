/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1051.lean` (google-deepmind/formal-conjectures, commit
f3327090153c122768736095772cb698175ee31b):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.NumberTheory.ErdosProblem1051Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Erdős Problem 1051: the rapid-growth case

For every strictly increasing sequence of integers $a(0) < a(1) < \cdots$ such that some real
number $C > 0$ satisfies $a(n+1) \ge C\,a(n)^2$ for every natural number $n$, the sum
$\sum_{n \ge 0} \frac{1}{a(n)\,a(n+1)}$ (`ErdosSeries a`) is irrational. In this sum a term whose
denominator $a(n)\,a(n+1)$ is $0$ counts as $0$, and the sum of a family of terms that is not
summable is $0$.
-/

namespace MathlibExt.NumberTheory.ErdosProblem1051Wanted

open Finset

-- A sequence of positive integers with `a (n + 1) ≥ C * a n ^ 2`, `C * a 0 ≥ 2` and
-- `C * (C * a 0) ≥ 2` has a summable, irrational series of reciprocal products: if the sum were
-- rational, a common denominator of its first terms times the tail of the series would be a
-- positive integer below one.
private theorem summable_irrational_of_sq_le (a : ℕ → ℤ) (C : ℝ) (hC : 0 < C)
    (hpos : ∀ n, 1 ≤ a n) (hgrow : ∀ n, C * (a n : ℝ) ^ 2 ≤ a (n + 1))
    (h0 : 2 ≤ C * a 0) (h0' : 2 ≤ C * (C * a 0)) :
    Summable (fun n => 1 / ((a n : ℝ) * (a (n + 1) : ℝ))) ∧
      Irrational (∑' n, 1 / ((a n : ℝ) * (a (n + 1) : ℝ))) := by
  have hx1 : ∀ n, (1 : ℝ) ≤ a n := fun n => by exact_mod_cast hpos n
  have hxpos : ∀ n, (0 : ℝ) < a n := fun n => lt_of_lt_of_le one_pos (hx1 n)
  have hCx : ∀ n, 2 ≤ C * a n := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have := hgrow n
      nlinarith
  have hdouble : ∀ n, 2 * (a n : ℝ) ≤ a (n + 1) := fun n => by
    have := hgrow n; have := hCx n; have := hxpos n; nlinarith
  have hge0 : ∀ n, (a 0 : ℝ) ≤ a n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => have := hdouble n; have := hxpos n; linarith
  -- The product of the first `N` terms is at most `C a_N / C ^ N`.
  have hprod : ∀ N, C ^ N * ∏ n ∈ range N, (a n : ℝ) ≤ C * a N := by
    intro N
    induction N with
    | zero => simp only [pow_zero, prod_range_zero, mul_one]; linarith
    | succ N ih =>
      rw [prod_range_succ, pow_succ]
      have := hgrow N
      have := hCx N
      calc C ^ N * C * ((∏ n ∈ range N, (a n : ℝ)) * a N)
          = (C ^ N * ∏ n ∈ range N, (a n : ℝ)) * (C * a N) := by ring
        _ ≤ (C * a N) * (C * a N) := by gcongr
        _ = C * (C * (a N : ℝ) ^ 2) := by ring
        _ ≤ C * a (N + 1) := by gcongr
  -- The terms grow at least like `(2 / C) ^ (N + 1)`.
  have hgrowth : ∀ N, (2 : ℝ) ^ (N + 1) ≤ C ^ (N + 1) * a N := by
    intro N
    induction N with
    | zero => simpa using h0
    | succ N ih =>
      have := hgrow N
      have h2 : 2 ≤ C * (C * a N) := by
        have := hge0 N
        have : C * (C * a 0) ≤ C * (C * a N) := by gcongr
        linarith
      calc (2 : ℝ) ^ (N + 1 + 1) = 2 * 2 ^ (N + 1) := by ring
        _ ≤ (C * (C * a N)) * (C ^ (N + 1) * a N) := by gcongr
        _ = C ^ (N + 1 + 1) * (C * (a N : ℝ) ^ 2) := by ring
        _ ≤ C ^ (N + 1 + 1) * a (N + 1) := by gcongr
  set t : ℕ → ℝ := fun n => 1 / ((a n : ℝ) * (a (n + 1) : ℝ)) with ht
  have htpos : ∀ n, 0 < t n := fun n => by
    have := hxpos n; have := hxpos (n + 1); simp only [ht]; positivity
  have hthalf : ∀ n, t (n + 1) ≤ t n * (1 / 2) := fun n => by
    have h1 := hdouble (n + 1)
    have h2 := hdouble n
    have h3 := hxpos n
    have h4 := hxpos (n + 1)
    have : t n * (1 / 2) = 1 / (2 * ((a n : ℝ) * a (n + 1))) := by
      simp only [ht]; field_simp
    rw [this]
    simp only [ht]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hgeom : ∀ N k, t (k + N) ≤ t N * (1 / 2) ^ k := by
    intro N k
    induction k with
    | zero => simp
    | succ k ih =>
      calc t (k + 1 + N) = t (k + N + 1) := by rw [add_right_comm]
        _ ≤ t (k + N) * (1 / 2) := hthalf _
        _ ≤ t N * (1 / 2) ^ k * (1 / 2) := by gcongr
        _ = t N * (1 / 2) ^ (k + 1) := by ring
  have hsum : Summable t :=
    Summable.of_nonneg_of_le (fun n => (htpos n).le) (fun n => by simpa using hgeom 0 n)
      (summable_geometric_two.mul_left (t 0))
  refine ⟨hsum, ?_⟩
  rintro ⟨r, hr⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((r.den : ℝ) * C) (by norm_num : (1 : ℝ) < 2)
  set D : ℤ := ∏ n ∈ range (N + 1), a n with hD
  have hDpos : 0 < D := prod_pos fun n _ => lt_of_lt_of_le one_pos (hpos n)
  -- `D` is a common multiple of the denominators of the first `N` terms.
  have hdvd : ∀ n ∈ range N, a n * a (n + 1) ∣ D := by
    intro n hn
    rw [mem_range] at hn
    have hsub : ({n, n + 1} : Finset ℕ) ⊆ range (N + 1) := by
      intro m hm
      simp only [mem_insert, mem_singleton] at hm
      rw [mem_range]
      omega
    have := prod_dvd_prod_of_subset _ _ a hsub
    rwa [prod_pair (by omega)] at this
  set Z : ℤ := ∑ n ∈ range N, D / (a n * a (n + 1)) with hZ
  have hhead : (D : ℝ) * ∑ n ∈ range N, t n = Z := by
    rw [hZ, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hne : ((a n * a (n + 1) : ℤ) : ℝ) ≠ 0 := by
      have := hxpos n; have := hxpos (n + 1); push_cast; positivity
    rw [Int.cast_div (hdvd n hn) hne]
    simp only [ht]
    push_cast
    ring
  have hsplit := hsum.sum_add_tsum_nat_add N
  set T := ∑' i, t (i + N) with hT
  have hTsum : Summable fun i => t (i + N) := (summable_nat_add_iff N).mpr hsum
  have hTpos : 0 < T := hTsum.tsum_pos (fun i => (htpos _).le) 0 (htpos _)
  have hTle : T ≤ t N * 2 := by
    calc T ≤ ∑' k, t N * (1 / 2) ^ k :=
          hTsum.tsum_le_tsum (fun k => hgeom N k) (summable_geometric_two.mul_left (t N))
      _ = t N * 2 := by rw [tsum_mul_left, tsum_geometric_two]
  -- If the sum is `r`, then `r.den * D * T` is an integer, and it is positive.
  have hz : ((r.num * D - r.den * Z : ℤ) : ℝ) = r.den * D * T := by
    have hrS : (r : ℝ) = ∑' i, t i := hr
    rw [Rat.cast_def] at hrS
    have hden : (r.den : ℝ) ≠ 0 := by positivity
    rw [← hsplit] at hrS
    push_cast
    rw [← hhead]
    field_simp at hrS
    linear_combination (D : ℝ) * hrS
  have hzpos : (0 : ℝ) < ((r.num * D - r.den * Z : ℤ) : ℝ) := by
    rw [hz]
    have : (0 : ℝ) < D := by exact_mod_cast hDpos
    positivity
  have hz1 : (1 : ℝ) ≤ ((r.num * D - r.den * Z : ℤ) : ℝ) := by
    have : (0 : ℤ) < r.num * D - r.den * Z := by exact_mod_cast hzpos
    exact_mod_cast this
  -- But `r.den * D * T < 1` by the choice of `N`.
  have hDcast : (D : ℝ) = (∏ n ∈ range N, (a n : ℝ)) * a N := by
    rw [hD, prod_range_succ]; push_cast; ring
  have hP : 0 ≤ ∏ n ∈ range N, (a n : ℝ) := prod_nonneg fun n _ => (hxpos n).le
  have hX := hxpos N
  have hY := hxpos (N + 1)
  have hpN := hprod N
  have hgN := hgrowth N
  have hYN := hgrow N
  have hden1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have hCN : 0 < C ^ N := pow_pos hC N
  have hkey : 2 * (r.den : ℝ) < C ^ N * a N := by
    have : C * (2 * r.den) < C * (C ^ N * a N) := by
      calc C * (2 * r.den) = 2 * (r.den * C) := by ring
        _ < 2 * 2 ^ N := by linarith
        _ = 2 ^ (N + 1) := by ring
        _ ≤ C ^ (N + 1) * a N := hgN
        _ = C * (C ^ N * a N) := by ring
    exact lt_of_mul_lt_mul_left this hC.le
  have hupper : (r.den : ℝ) * D * T < 1 := by
    have h1 : (r.den : ℝ) * D * T ≤ r.den * D * (t N * 2) := by
      gcongr
    have h2 : (D : ℝ) * t N = (∏ n ∈ range N, (a n : ℝ)) / a (N + 1) := by
      rw [hDcast]; simp only [ht]; field_simp
    have h3 : (C ^ N * a N) * (2 * r.den * (∏ n ∈ range N, (a n : ℝ))) ≤
        (2 * r.den) * (C * (a N : ℝ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hpN (by positivity : (0 : ℝ) ≤ 2 * r.den * a N)
      nlinarith
    have h4 : 2 * (r.den : ℝ) * (∏ n ∈ range N, (a n : ℝ)) < a (N + 1) := by
      refine lt_of_not_ge fun hcon => ?_
      have : (C ^ N * a N) * a (N + 1) ≤ (2 * r.den) * a (N + 1) := by
        calc (C ^ N * a N) * a (N + 1)
            ≤ (C ^ N * a N) * (2 * r.den * (∏ n ∈ range N, (a n : ℝ))) := by gcongr
          _ ≤ (2 * r.den) * (C * (a N : ℝ) ^ 2) := h3
          _ ≤ (2 * r.den) * a (N + 1) := by gcongr
      have := lt_of_mul_lt_mul_right (lt_of_lt_of_le (mul_lt_mul_of_pos_right hkey hY) this) hY.le
      linarith
    calc (r.den : ℝ) * D * T ≤ r.den * D * (t N * 2) := h1
      _ = 2 * r.den * (D * t N) := by ring
      _ = 2 * r.den * ((∏ n ∈ range N, (a n : ℝ)) / a (N + 1)) := by rw [h2]
      _ < 1 := by
        rw [mul_div_assoc', div_lt_one hY]
        linarith
  linarith

/--
**Rapid growth case of Erdős Problem 1051, as a statement.** This is `rapidGrowthCase`: for every
strictly increasing sequence of integers $a$ such that $a(n+1) \ge C\,a(n)^2$ for some $C > 0$ and
every $n$, the sum $\sum_{n} \frac{1}{a(n)\,a(n+1)}$ (`ErdosSeries a`) is irrational.

As of 7 December 2026, Erdős Problems, Problem 1051 (erdosproblems.com/1051), reports (as of 28
November 2026) that “[i]n [Er88c] Erdős notes this is true if $a_n\to \infty$ 'rapidly'”, and K.
Barreto, J. Kang, S.-H. Kim, V. Kovač and S. Zhang, “Irrationality of rapidly converging series: a
problem of Erdős and Graham”, Bull. London Math. Soc. 58(8) (2026), e70457, state in their abstract
(text of arXiv:2601.21442v3): “we show that the double exponential growth condition
$\limsup_{n\to\infty}a_n^{1/\phi^n}=\infty$ for a strictly increasing sequence of positive
integers $\{a_n\}_{n=1}^\infty$ is sufficient for the series $\sum_{n=1}^\infty 1/(a_n a_{n+1})$ to
have an irrational sum; here $\phi$ denotes the golden ratio.” This Lean statement is not settled
by the sources quoted here.

Source: K. Barreto, J. Kang, S.-H. Kim, V. Kovač, S. Zhang, Irrationality of rapidly converging
series: a problem of Erdős and Graham, arXiv:2601.21442v3 (2026),
https://arxiv.org/abs/2601.21442v3, published as Bull. London Math. Soc. 58 (2026), e70457,
doi:10.1112/blms.70457; T. Feng et al., Semi-Autonomous Mathematics Discovery with Gemini: a case
study on the Erdős problems, arXiv:2601.22401 (2026), https://arxiv.org/abs/2601.22401; Erdős
Problems #1051, https://www.erdosproblems.com/1051.
-/
public theorem rapidGrowthCase_holds : rapidGrowthCase := by
  rw [rapidGrowthCase_iff]
  rintro a ha ⟨C, hC, hgrowth⟩
  rw [erdosSeries_eq]
  -- A strictly increasing integer sequence satisfies `a 0 + n ≤ a n`.
  have hlin : ∀ n : ℕ, a 0 + n ≤ a n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := ha (Nat.lt_add_one n)
      push_cast
      omega
  -- From some index `M` on, the hypotheses of `summable_irrational_of_sq_le` hold.
  obtain ⟨M, hM⟩ := exists_nat_ge (max (max 1 (2 / C)) (2 / C ^ 2) - a 0)
  have haM : max (max 1 (2 / C)) (2 / C ^ 2) ≤ (a M : ℝ) := by
    have : ((a 0 + M : ℤ) : ℝ) ≤ a M := by exact_mod_cast hlin M
    push_cast at this
    linarith
  have h1 : (1 : ℝ) ≤ a M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) haM
  have h2 : 2 ≤ C * a M := by
    have : 2 / C ≤ a M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) haM
    rw [div_le_iff₀ hC] at this
    linarith
  have h3 : 2 ≤ C * (C * a M) := by
    have : 2 / C ^ 2 ≤ a M := le_trans (le_max_right _ _) haM
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hpos : ∀ k, 1 ≤ a (k + M) := by
    intro k
    have : a M ≤ a (k + M) := ha.monotone (Nat.le_add_left M k)
    have : (1 : ℤ) ≤ a M := by exact_mod_cast h1
    omega
  have hgrow : ∀ k, C * (a (k + M) : ℝ) ^ 2 ≤ a (k + 1 + M) := fun k => by
    rw [add_right_comm]
    exact hgrowth (k + M)
  obtain ⟨hsum, hirr⟩ := summable_irrational_of_sq_le (fun k => a (k + M)) C hC hpos hgrow
    (by simpa using h2) (by simpa using h3)
  have hfun : (fun k => 1 / ((a (k + M) : ℝ) * (a (k + 1 + M) : ℝ))) =
      fun k => 1 / ((a (k + M) : ℝ) * (a (k + M + 1) : ℝ)) := by
    funext k
    rw [add_right_comm]
  rw [hfun] at hsum hirr
  -- The series is its first `M` terms, a rational number, plus the irrational tail.
  have hsum' : Summable fun n => 1 / ((a n : ℝ) * (a (n + 1) : ℝ)) :=
    (summable_nat_add_iff M).mp hsum
  rw [← hsum'.sum_add_tsum_nat_add M]
  have hrat : ∑ i ∈ range M, 1 / ((a i : ℝ) * (a (i + 1) : ℝ)) =
      ((∑ i ∈ range M, 1 / ((a i : ℚ) * (a (i + 1) : ℚ)) : ℚ) : ℝ) := by
    push_cast
    rfl
  rw [hrat]
  exact hirr.ratCast_add _

end MathlibExt.NumberTheory.ErdosProblem1051Wanted
