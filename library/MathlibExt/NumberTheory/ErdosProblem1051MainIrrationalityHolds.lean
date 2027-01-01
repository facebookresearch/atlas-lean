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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Erdős Problem 1051: irrationality of rapidly converging reciprocal-pair series

This module proves that `∑ₙ 1 / (aₙ * aₙ₊₁)` is irrational for every strictly increasing integer
sequence `a` whose normalized roots `aₙ ^ (1 / 2 ^ n)` are eventually at least some `c > 1`.

## Main definitions

* `MathlibExt.NumberTheory.ErdosProblem1051Wanted.GrowthCondition`: the growth hypothesis
  `∃ c > 1, ∀ᶠ n, c ≤ aₙ ^ (1 / 2 ^ n)`.
* `MathlibExt.NumberTheory.ErdosProblem1051Wanted.ErdosSeries`: the series `∑ₙ 1 / (aₙ * aₙ₊₁)`.
* `MathlibExt.NumberTheory.ErdosProblem1051Wanted.mainIrrationality`: the irrationality statement.

## Main results

* `MathlibExt.NumberTheory.ErdosProblem1051Wanted.mainIrrationality_holds`: every strictly
  increasing integer sequence satisfying `GrowthCondition` has an irrational `ErdosSeries`.

## Proof sketch

Passing to a tail, which changes the sum by a rational number, we may assume `0 < aₙ` and
`d * 2 ^ n ≤ log aₙ` for all `n`, with `d = log c > 0`. Then `aₙ * aₙ₊₁ ^ (3 / 4)` times the tail
`∑_{k ≥ n} 1 / (aₖ * aₖ₊₁)` is at most a geometric sum `C`. If the series were rational with
denominator `q`, then `q * a₀ ⋯ aₙ` times that tail would be a positive integer, hence at least
one. With `Pₙ = log (q * a₀ ⋯ aₙ₋₁) + log C` this gives `(3 / 4) * log aₙ₊₁ ≤ Pₙ`, so
`Pₙ ≥ d * 2 ^ n` and `Pₙ₊₂ ≤ Pₙ₊₁ + (4 / 3) * Pₙ`. The second inequality forces
`Pₙ = O((19 / 10) ^ n)`, which contradicts the first.

## References

* K. Barreto, J. Kang, S.-H. Kim, V. Kovač, S. Zhang, Irrationality of rapidly converging
  series: a problem of Erdős and Graham, arXiv:2601.21442 (2026), https://arxiv.org/abs/2601.21442,
  published as Bull. London Math. Soc. 58 (2026), e70457, doi:10.1112/blms.70457.
* T. Feng et al., Semi-Autonomous Mathematics Discovery with Gemini: a case study on the Erdős
  problems, arXiv:2601.22401 (2026), https://arxiv.org/abs/2601.22401.
* Erdős Problems #1051, https://www.erdosproblems.com/1051.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem1051Wanted

section Helpers

open Real Finset

-- The two-step recurrence has characteristic root strictly below two.
private lemma growth_contradiction (P : ℕ → ℝ) {d : ℝ} (hd : 0 < d)
    (lower : ∀ n, d * 2 ^ n ≤ P n)
    (step : ∀ n, P (n + 2) ≤ P (n + 1) + 4 / 3 * P n) : False := by
  let D := P 0 + P 1
  have h₀ : 0 < P 0 := lt_of_lt_of_le (by positivity) (lower 0)
  have h₁ : 0 < P 1 := lt_of_lt_of_le (by positivity) (lower 1)
  have hD : 0 < D := add_pos h₀ h₁
  have upper (n : ℕ) : P n ≤ D * (19 / 10) ^ n := by
    induction n using Nat.twoStepInduction with
    | zero => simp [D, h₁.le]
    | one => simp only [pow_one, D]; linarith
    | more n ih jh =>
      rw [pow_succ] at jh
      rw [pow_succ, pow_succ]
      linarith [step n, show 0 < D * (19 / 10 : ℝ) ^ n by positivity]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hd hD) (show (19 / 10 : ℝ) / 2 < 1 by norm_num)
  rw [div_pow, div_lt_div_iff₀ (by positivity) hD] at hn
  linarith [upper n, lower n]

private noncomputable def term (a : ℕ → ℤ) (n : ℕ) : ℝ :=
  1 / ((a n : ℝ) * a (n + 1))

variable {a : ℕ → ℤ} {d : ℝ}

-- Reserve a quarter of the logarithm of the second factor for geometric decay.
private lemma scaled_term (ha : StrictMono a) (hp : ∀ n, 0 < (a n : ℝ))
    (hd : 0 < d) (hg : ∀ n, d * 2 ^ n ≤ log (a n)) (n k : ℕ) :
    ((a n : ℝ) * exp (3 / 4 * log (a (n + 1)))) * term a (k + n) ≤
      exp (-d / 4) ^ k := by
  have h₀ := hp n
  have h₁ := hp (k + n)
  have h₂ := hp (k + n + 1)
  have hle : (a n : ℝ) ≤ a (k + n) := by exact_mod_cast ha.monotone (Nat.le_add_left n k)
  have hle' : (a (n + 1) : ℝ) ≤ a (k + n + 1) := by
    exact_mod_cast ha.monotone (Nat.succ_le_succ (Nat.le_add_left n k))
  have hk : (k : ℝ) ≤ 2 ^ (k + n + 1) := by
    exact_mod_cast (show k ≤ k + n + 1 by omega).trans (k + n + 1).lt_two_pow_self.le
  unfold term
  rw [← exp_nat_mul, ← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul h₀.ne' (by positivity),
    log_div one_ne_zero (by positivity), log_mul h₁.ne' h₂.ne', log_one, log_exp, log_exp]
  linarith [log_le_log h₀ hle, log_le_log (hp _) hle', hg (k + n + 1),
    mul_le_mul_of_nonneg_left hk hd.le]

-- Clearing the first n terms needs only one copy of each denominator.
private lemma integral_tail (hp : ∀ n, 0 < (a n : ℝ)) (hs : Summable (term a))
    (q : ℤ) (hq : ∃ z : ℤ, (q : ℝ) * ErdosSeries a = z) (n : ℕ) :
    ∃ z : ℤ, ((q * ∏ i ∈ range n, a i : ℤ) : ℝ) * a n *
      (∑' k, term a (k + n)) = z := by
  induction n with
  | zero =>
    obtain ⟨z, hz⟩ := hq
    refine ⟨z * a 0, ?_⟩
    simp only [prod_range_zero, mul_one, Nat.add_zero, Int.cast_mul, ← hz]
    rw [erdosSeries_eq]
    unfold term
    ring
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z * a (n + 1) - q * ∏ i ∈ range n, a i, ?_⟩
    have ht := ((summable_nat_add_iff n).2 hs).tsum_eq_zero_add
    simp only [zero_add, Nat.add_right_comm _ 1 n, Nat.add_assoc] at ht
    rw [ht] at hz
    rw [prod_range_succ, ← mul_assoc, Int.cast_sub, Int.cast_mul z, ← hz, Int.cast_mul]
    have hn := (hp n).ne'
    have hm := (hp (n + 1)).ne'
    simp only [term]
    field_simp
    ring

private lemma positive_case (ha : StrictMono a) (hp : ∀ n, 0 < (a n : ℝ))
    (hd : 0 < d) (hg : ∀ n, d * 2 ^ n ≤ log (a n)) :
    Summable (term a) ∧ Irrational (ErdosSeries a) := by
  let g := fun k : ℕ => exp (-d / 4) ^ k
  let B := fun n => (a n : ℝ) * exp (3 / 4 * log (a (n + 1)))
  have hB (n) : 0 < B n := mul_pos (hp n) (exp_pos _)
  have hterm (n) : 0 < term a n := one_div_pos.mpr (mul_pos (hp n) (hp _))
  have hs : Summable g := summable_geometric_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (by linarith))
  have ht : Summable (term a) := by
    apply (summable_mul_left_iff (hB 0).ne').mp
    exact Summable.of_nonneg_of_le (fun k => (mul_pos (hB 0) (hterm k)).le)
      (scaled_term ha hp hd hg 0) hs
  refine ⟨ht, ?_⟩
  rintro ⟨r, hr⟩
  let q : ℤ := r.den
  have hq : 0 < (q : ℝ) := by unfold q; exact_mod_cast r.den_pos
  have hrat : ∃ z : ℤ, (q : ℝ) * ErdosSeries a = z := by
    refine ⟨r.num, ?_⟩
    rw [← hr, Rat.cast_def]
    simp only [q, Int.cast_natCast] at *
    field_simp
  let Q := fun n => q * ∏ i ∈ range n, a i
  have hQ (n) : 0 < (Q n : ℝ) := by
    simp only [Q, Int.cast_mul, Int.cast_prod]
    exact mul_pos hq (prod_pos fun i _ => hp i)
  let C := ∑' k, g k
  have hC : 0 < C := hs.tsum_pos (fun i => pow_nonneg (exp_pos _).le i) 0 (by simp [g])
  -- Comparing the integral tail with the geometric bound cancels the factor a n.
  let P := fun n => log (Q n) + log C
  have bound (n : ℕ) : 3 / 4 * log (a (n + 1)) ≤ P n := by
    let T := ∑' k, term a (k + n)
    have hs' := (summable_nat_add_iff n).2 ht
    have hT : 0 < T := hs'.tsum_pos (fun k => (hterm _).le) 0 (hterm _)
    have hu : B n * T ≤ C := by
      unfold T
      rw [← hs'.tsum_mul_left]
      exact (hs'.mul_left _).tsum_le_tsum (scaled_term ha hp hd hg n) hs
    obtain ⟨z, hz⟩ := integral_tail hp ht q hrat n
    change (Q n : ℝ) * a n * T = z at hz
    have hz' : 0 < z := by
      exact_mod_cast (hz ▸ mul_pos (mul_pos (hQ n) (hp n)) hT : (0 : ℝ) < z)
    have hl : 1 ≤ (Q n : ℝ) * a n * T := by
      rw [hz]
      exact_mod_cast (show 1 ≤ z by omega)
    unfold P
    rw [← log_mul (hQ n).ne' hC.ne', ← exp_le_exp, exp_log (mul_pos (hQ n) hC)]
    calc
      _ ≤ exp (3 / 4 * log (a (n + 1))) * ((Q n : ℝ) * a n * T) :=
        le_mul_of_one_le_right (exp_pos _).le hl
      _ = (Q n : ℝ) * (B n * T) := by unfold B; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (hQ n).le
  apply growth_contradiction P hd
  · intro n
    have h := hg (n + 1)
    rw [pow_succ] at h
    linarith [bound n, show 0 < d * 2 ^ n by positivity]
  · intro n
    have he : Q (n + 2) = Q (n + 1) * a (n + 1) := by
      simp only [Q, prod_range_succ, mul_assoc]
    have he' : P (n + 2) = P (n + 1) + log (a (n + 1)) := by
      unfold P
      rw [he, Int.cast_mul, log_mul (hQ _).ne' (hp _).ne']
      ring
    linarith [bound n]

end Helpers

/--
**The main irrationality statement of Erdős Problem 1051, as a statement.** Erdős Problem 1051 asks
whether $\sum_{n=1}^{\infty}\frac{1}{a_na_{n+1}}$ is irrational for every sequence of integers
$1\leq a_1<a_2<\cdots$ with $\liminf a_n^{1/2^n}>1$. It is posed in Erdős Problems, Problem 1051
(erdosproblems.com/1051).

As of 7 December 2026, this Lean statement is not proved here. Erdős Problems, Problem 1051, reports
(as of 28 November 2026) “This was solved in the affirmative by Aletheia” (T. Feng et al.,
arXiv:2601.22401, unrefereed preprint) and that this “was extended by Barreto, Kang, Kim, Kovač, and
Zhang”, who “essentially give a complete answer”. K. Barreto, J. Kang, S.-H. Kim, V. Kovač and S.
Zhang, “Irrationality of rapidly converging series: a problem of Erdős and Graham”, Bull. London
Math. Soc. 58(8) (2026), e70457, write in their abstract (text of arXiv:2601.21442v3): “The original
problem was autonomously solved by the AI agent *Aletheia*, powered by Gemini Deep Think, while the
remaining material is largely a product of human-AI interactions.”

Source: K. Barreto, J. Kang, S.-H. Kim, V. Kovač, S. Zhang, Irrationality of rapidly converging
series: a problem of Erdős and Graham, arXiv:2601.21442 (2026), https://arxiv.org/abs/2601.21442,
published as Bull. London Math. Soc. 58 (2026), e70457, doi:10.1112/blms.70457; T. Feng et al.,
Semi-Autonomous Mathematics Discovery with Gemini: a case study on the Erdős problems,
arXiv:2601.22401 (2026), https://arxiv.org/abs/2601.22401; Erdős Problems #1051,
https://www.erdosproblems.com/1051.
-/
public theorem mainIrrationality_holds : mainIrrationality := by
  rintro a ha ⟨c, hc, hg⟩
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 hg
  have hinc (n : ℕ) : a 0 + n ≤ a n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have : a n < a (n + 1) := ha (Nat.lt_succ_self n)
      omega
  let N := m + (a 0).natAbs + 1
  let b := fun n => a (n + N)
  have hb : StrictMono b := fun _ _ h => ha (Nat.add_lt_add_right h N)
  have hp (n) : 0 < (b n : ℝ) := by
    have := hinc (n + N)
    exact_mod_cast (show 0 < b n by unfold b; unfold N at *; omega)
  have hd := Real.log_pos hc
  have hl (n : ℕ) : Real.log c * 2 ^ n ≤ Real.log (b n) := by
    have h := Real.log_le_log (zero_lt_one.trans hc) (hm (n + N) (by unfold N; omega))
    rw [Real.log_rpow (hp n), one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_right n N)) hd.le) h
  obtain ⟨hs, hi⟩ := positive_case hb hp hd hl
  have hs' : Summable (term a) := by
    apply (summable_nat_add_iff N).mp
    change Summable (fun n => term b n) at hs
    simpa only [term, b, Nat.add_right_comm _ 1 N] using hs
  let r : ℚ := ∑ i ∈ Finset.range N, 1 / ((a i : ℚ) * a (i + 1))
  have he : (r : ℝ) = ∑ i ∈ Finset.range N, term a i := by simp [r, term]
  have h := hi.ratCast_add r
  rw [he] at h
  rw [erdosSeries_eq]
  change Irrational (∑' n, term a n)
  rw [← hs'.sum_add_tsum_nat_add N]
  simpa only [erdosSeries_eq, b, term, Nat.add_right_comm _ 1 N] using h

end MathlibExt.NumberTheory.ErdosProblem1051Wanted
