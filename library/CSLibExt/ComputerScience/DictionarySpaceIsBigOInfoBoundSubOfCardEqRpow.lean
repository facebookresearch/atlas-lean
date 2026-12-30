/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.DictionarySpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import MathlibExt.Combinatorics.BinomialPowerBounds

/-!
# Information-theoretic space bound for a polynomial universe

For a real constant $c > 1$ and finite universes $U_n$, the information-theoretic space bound
$\mathcal{B}(U_n, n) = \lceil \log_2 \binom{|U_n|}{n} \rceil$ is $(c - 1)\, n \log_2 n + O(n)$ as
$n \to \infty$ along the $n$ with $|U_n| = n^c$.

For $n \ge 1$ with $|U_n| = n^c$, the hypothesis $c > 1$ gives $n \le |U_n|$, so
`Nat.logb_choose_bounds` puts $\log_2 \binom{|U_n|}{n}$ between $n \log_2 (|U_n| / n)$ and
$n \log_2 (|U_n| / n) + n \log_2 e$, where $n \log_2 (|U_n| / n) = (c - 1)\, n \log_2 n$. Rounding
up adds less than $1 \le n$, so the difference lies between $0$ and $(\log_2 e + 1)\, n$.

## Main results

* `Cslib.Algorithms.Lean.DictionarySpace.isBigO_infoBound_sub_of_card_eq_rpow`: for $c > 1$,
  $\mathcal{B}(U_n, n) - (c - 1)\, n \log_2 n = O(n)$ as $n \to \infty$ along the $n$ with
  $|U_n| = n^c$.

## References

* Michael A. Bender, Alex Conway, Martín Farach-Colton, William Kuszmaul, Guido Tagliavini,
  *Iceberg Hashing: Optimizing Many Hash-Table Criteria at Once*, Journal of the ACM 70(6)
  (2023), arXiv:2109.04548v3 (the version read), §7, opening paragraph (p. 30).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.DictionarySpace

open Filter

/-- **Information-theoretic space bound for a polynomial universe.** Let $c > 1$ be a real
constant and, for each $n \in \mathbb{N}$, let $U_n$ be a finite universe. When $|U_n| = n^c$, the
information-theoretic space bound
$\mathcal{B}(U_n, n) = \lceil \log_2 \binom{|U_n|}{n} \rceil$ is
$(c - 1)\, n \log_2 n + O(n)$ as $n \to \infty$: there are $K$ and $n_0$ such that
$|\mathcal{B}(U_n, n) - (c - 1)\, n \log_2 n| \le K n$ for every $n \ge n_0$ with
$|U_n| = n^c$. Here $n^c$ is the real power, so $|U_n| = n^c$ holds only for the $n$ with $n^c$ an
integer. The source estimates $\log_2 \binom{|U|}{n}$ as $n \log_2 (|U| / n) - O(n)$ for a set of
$n$ keys from any universe $U$; this statement is the case $|U_n| = n^c$ of that estimate, where
$n \log_2 (|U_n| / n) = (c - 1)\, n \log_2 n$, for the bound rounded up to a whole number of bits.

Source: Michael A. Bender, Alex Conway, Martín Farach-Colton, William Kuszmaul, Guido Tagliavini,
*Iceberg Hashing: Optimizing Many Hash-Table Criteria at Once*, Journal of the ACM 70(6) (2023),
arXiv:2109.04548v3 (the version read), §7, opening paragraph (p. 30). -/
public theorem isBigO_infoBound_sub_of_card_eq_rpow {c : ℝ} (hc : 1 < c)
    (U : ℕ → Type*) [∀ n, Fintype (U n)] :
    (fun n : ℕ ↦ (infoBound (U n) n : ℝ) - (c - 1) * n * Real.logb 2 n)
      =O[atTop ⊓ 𝓟 {n | (Fintype.card (U n) : ℝ) = (n : ℝ) ^ c}] fun n ↦ (n : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (Real.logb 2 (Real.exp 1) + 1) ?_
  rw [eventually_inf_principal]
  filter_upwards [eventually_ge_atTop 1] with n hn hcard
  have hcard : (Fintype.card (U n) : ℝ) = (n : ℝ) ^ c := hcard
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hle : n ≤ Fintype.card (U n) := by
    have h := Real.rpow_le_rpow_of_exponent_le hn1 hc.le
    rw [Real.rpow_one, ← hcard] at h
    exact_mod_cast h
  have hlog : Real.logb 2 ((Fintype.card (U n) : ℝ) / n) = (c - 1) * Real.logb 2 n := by
    rw [hcard, Real.logb_div (Real.rpow_pos_of_pos hn0 c).ne' hn0.ne',
      Real.logb_rpow_eq_mul_logb_of_pos hn0]
    ring
  obtain ⟨hlow, hupp⟩ := Nat.logb_choose_bounds hle
  rw [hlog] at hlow hupp
  have hchoose : (1 : ℝ) ≤ (Fintype.card (U n)).choose n := by
    exact_mod_cast Nat.choose_pos hle
  have hceil : infoBound (U n) n = ⌈Real.logb 2 ((Fintype.card (U n)).choose n)⌉₊ := by
    simpa [infoBound] using (Real.natCeil_logb_natCast 2 ((Fintype.card (U n)).choose n)).symm
  have hB := Nat.le_ceil (Real.logb 2 ((Fintype.card (U n)).choose n))
  have hB' := Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two hchoose)
  rw [← hceil] at hB hB'
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hn0.le]
  linarith

end Cslib.Algorithms.Lean.DictionarySpace
