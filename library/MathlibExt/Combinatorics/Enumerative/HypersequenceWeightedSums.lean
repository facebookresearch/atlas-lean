/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import MathlibExt.Combinatorics.Enumerative.AlternatingBinomialPowerSumStirling
public import MathlibExt.Combinatorics.Enumerative.Hypersequence
public import MathlibExt.NumberTheory.HyperLeonardo
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.AlternatingBinomialPowerSmallCases
import MathlibExt.Combinatorics.Enumerative.AlternatingBinomialPowerSumRecurrences
import MathlibExt.Combinatorics.Enumerative.HypersequenceAbelSummation
import MathlibExt.Combinatorics.Enumerative.HypersequenceBinomial
import MathlibExt.NumberTheory.Recurrences.HyperFibonacciBinomial

/-!
# Recurrence and closed forms for power-weighted sums of hypersequences

For a complex sequence, a natural generation $r$, a natural cutoff $n$, and a natural
power $\ell$ (with $0^0 = 1$), the weighted sum satisfies a recurrence in the power.
Its coefficients can be written either as alternating binomial power sums or using
Stirling numbers of the second kind. For the Fibonacci sequence, the power-weighted
sum through any natural cutoff equals the difference of two shifted Fibonacci sums, one
at the cutoff and one at zero. The proof telescopes in the binomial order using the shift
identity and the Fibonacci recurrence.

The hyperfibonacci numbers are the hypersequences of the Fibonacci numbers $F_k$. With their
closed form and the binomial formulas for hypersequences, this gives, for $r \ge 1$ and every
natural number $n$, two ways of writing $F_{n+2r}$ as a binomially weighted sum of
$F_0, \dots, F_n$ plus a binomially weighted sum of $F_2, F_4, \dots, F_{2r}$.

## References

* Daniele Parisse, *On Hypersequences of an Arbitrary Sequence and Their Weighted Sums*,
  INTEGERS 24 (2024), Article A70, pp. 1–31, Theorem 8, Equation (3.5), and Theorem 9
  (p. 13), Equations (3.7) and (3.8), with Corollary 3 (p. 13) the case $r = 0$. The proof of
  Theorem 9 uses Propositions 1, 3, and 4, in particular
  Equations (3.10), (3.23), and (3.33). The Fibonacci identity is Theorem 10,
  Equation (4.7), p. 25; the binomial-order step uses Equation (3.31). The Lucas identity is
  Theorem 11, Equation (4.9), p. 26. Its proof here uses the same binomial-order step for an
  arbitrary sequence satisfying the Fibonacci recurrence, retaining its initial term.
* Khristo N. Boyadzhiev, *Close Encounters with the Stirling Numbers of the Second Kind*,
  Mathematics Magazine 85 (2012), no. 4, pp. 252–266, p. 254 (the expansion in Proposition 1).
-/

namespace MetaMathlibExt

open Finset

/-- **Hyperfibonacci numbers are the hypersequences of the Fibonacci numbers.** Let $F_k$ denote
the $k$th Fibonacci number. For all natural numbers $r$ and $n$, the hyperfibonacci number
$F^{(r)}_n$ equals the $r$th hypersequence of the Fibonacci sequence at $n$, that is,
$F^{(r)}_n = a^{(r)}_n$ for $a_k = F_k$, where $a^{(0)}_n = a_n$ and
$a^{(r+1)}_n = \sum_{k=0}^{n} a^{(r)}_k$.

Source: Daniele Parisse, *On Hypersequences of an Arbitrary Sequence and Their Weighted Sums*,
INTEGERS 24 (2024), Article A70, Example 3 (hyperfibonacci numbers). -/
public theorem hyperFibonacci_eq_hypersequence (r n : ℕ) :
    hyperFibonacci r n = hypersequence Nat.fib r n := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih => simp [hyperFibonacci, hypersequence, ih]

/-- **Fibonacci numbers as binomially weighted sums.** Let $F_k$ denote the $k$th Fibonacci
number. For every natural number $r \ge 1$ and every natural number $n$,
$$F_{n+2r} = \sum_{k=0}^{n} \binom{n + r - 1 - k}{r - 1} F_k +
\sum_{k=0}^{r-1} \binom{n + k - 1}{k} F_{2(r-k)}$$
and
$$F_{n+2r} = \sum_{k=0}^{n} \binom{r + k - 1}{k} F_{n-k} +
\sum_{k=0}^{r-1} \binom{n + k - 1}{k} F_{2(r-k)}.$$

Source: Daniele Parisse, *On Hypersequences of an Arbitrary Sequence and Their Weighted Sums*,
INTEGERS 24 (2024), Article A70, Corollary 1 (`integers-2024-A70-cor-1`). -/
public theorem fib_add_two_mul_eq_sum_choose {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    Nat.fib (n + 2 * r) = ∑ k ∈ range (n + 1), (n + r - 1 - k).choose (r - 1) * Nat.fib k +
        ∑ k ∈ range r, (n + k - 1).choose k * Nat.fib (2 * (r - k)) ∧
      Nat.fib (n + 2 * r) = ∑ k ∈ range (n + 1), (r + k - 1).choose k * Nat.fib (n - k) +
        ∑ k ∈ range r, (n + k - 1).choose k * Nat.fib (2 * (r - k)) := by
  have hshift : Nat.fib (n + 2 * r) = hypersequence Nat.fib r n +
      ∑ k ∈ range r, (n + k - 1).choose k * Nat.fib (2 * (r - k)) := by
    have h := hyperFibonacci_eq_fib_sub_sum r n
    rw [hyperFibonacci_eq_hypersequence, eq_sub_iff_add_eq] at h
    exact_mod_cast h.symm
  have hcast (s m : ℕ) : hypersequence (fun k ↦ (Nat.fib k : ℂ)) s m =
      ((hypersequence Nat.fib s m : ℕ) : ℂ) := by
    induction s generalizing m with
    | zero => rfl
    | succ s ih => simp only [hypersequence_succ, Nat.cast_sum, ih]
  obtain ⟨h₁, h₂⟩ := hypersequence_eq_sum_choose (fun k ↦ (Nat.fib k : ℂ)) hr n
  rw [hcast] at h₁ h₂
  rw [hshift]
  constructor
  · congr 1
    exact_mod_cast h₁
  · congr 1
    exact_mod_cast h₂

/-- **Recurrence for power-weighted sums of hypersequences.** Let $a$ be a sequence of complex
numbers, let $a^{(r)}_k$ denote its hypersequence of generation $r$, and for natural numbers
$\ell$, $r$ and $n$ let $t^{(r)}_\ell(n) = \sum_{k=0}^{n} k^\ell a^{(r)}_k$, with the convention
$0^0 = 1$. Then for all natural numbers $\ell$, $r$ and $n$,
$$t^{(r)}_\ell(n) = (n + 1)^\ell a^{(r+1)}_n - \sum_{j=0}^{\ell-1} \binom{\ell}{j} t^{(r+1)}_j(n),$$
where the sum over $j$ is empty when $\ell = 0$.

Source: Daniele Parisse, *On Hypersequences of an Arbitrary Sequence and Their Weighted Sums*,
INTEGERS 24 (2024), Article A70, Theorem 8, Equation (3.5) (`integers-2024-A70-thm-8`). -/
public theorem sum_pow_mul_hypersequence_recurrence (a : ℕ → ℂ) (ℓ r n : ℕ) :
    ∑ k ∈ range (n + 1), (k : ℂ) ^ ℓ * hypersequence a r k =
      ((n : ℂ) + 1) ^ ℓ * hypersequence a (r + 1) n -
        ∑ j ∈ range ℓ, (ℓ.choose j : ℂ) *
          ∑ k ∈ range (n + 1), (k : ℂ) ^ j * hypersequence a (r + 1) k := by
  have hprefix (k : ℕ) :
      hypersequence (hypersequence a r) 1 k = hypersequence a (r + 1) k := by
    calc
      _ = ∑ i ∈ range (k + 1), hypersequence a r i := hypersequence_succ _ 0 k
      _ = _ := (hypersequence_succ a r k).symm
  have hdiff (x : ℂ) : (x + 1) ^ ℓ - x ^ ℓ = ∑ j ∈ range ℓ, (ℓ.choose j : ℂ) * x ^ j := by
    -- The degree-ℓ term cancels, leaving the sum empty when ℓ = 0.
    rw [add_pow, sum_range_succ]
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
    exact sum_congr rfl fun j _ => mul_comm _ _
  calc
    _ = ∑ k ∈ range (n + 1), hypersequence a r k * (k : ℂ) ^ ℓ :=
      sum_congr rfl fun k _ => mul_comm _ _
    _ = ((n : ℂ) + 1) ^ ℓ * hypersequence a (r + 1) n -
        ∑ k ∈ range (n + 1),
          (((k : ℂ) + 1) ^ ℓ - (k : ℂ) ^ ℓ) * hypersequence a (r + 1) k := by
      rw [sum_mul_eq_hypersequence_one_mul_add_sum (hypersequence a r) (fun k => (k : ℂ) ^ ℓ)]
      simp only [hprefix, Nat.cast_add, Nat.cast_one, mul_comm (hypersequence a (r + 1) n)]
      conv_rhs => rw [sub_eq_add_neg, ← sum_neg_distrib]
      congr 1
      exact sum_congr rfl fun k _ => by rw [← neg_mul, neg_sub, mul_comm]
    _ = _ := by
      simp only [hdiff, sum_mul]
      rw [sum_comm]
      congr 1
      exact sum_congr rfl fun j _ => by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by ac_rfl

/-- **Power-weighted sums of hypersequences.** Let $a$ be a sequence of complex numbers, let
$a^{(r)}_n$ denote its hypersequence of generation $r$, let
$p_{\ell,m}(x, y) = \sum_{i=0}^{m} (-1)^i \binom{m}{i} (ix + y)^\ell$ be the alternating binomial
power sum, and let $S(j, m)$ denote the Stirling numbers of the second kind. Then for all
natural numbers $\ell$, $n$ and $r$, with the convention $0^0 = 1$,
$$\sum_{k=0}^{n} k^\ell a^{(r)}_k = \sum_{m=0}^{\ell} p_{\ell,m}(1, n + 1)\, a^{(r+m+1)}_n$$
and
$$\sum_{k=0}^{n} k^\ell a^{(r)}_k = \sum_{j=0}^{\ell} \binom{\ell}{j}
\Bigl(\sum_{m=0}^{j} (-1)^m\, m!\, S(j, m)\, a^{(r+m+1)}_n\Bigr) (n + 1)^{\ell-j}.$$

Source: Daniele Parisse, *On Hypersequences of an Arbitrary Sequence and Their Weighted Sums*,
INTEGERS 24 (2024), Article A70, Theorem 9, Equations (3.7) and (3.8)
(`integers-2024-A70-thm-9`). -/
public theorem sum_pow_mul_hypersequence_eq (a : ℕ → ℂ) (ℓ n r : ℕ) :
    ∑ k ∈ range (n + 1), (k : ℂ) ^ ℓ * hypersequence a r k =
        ∑ m ∈ range (ℓ + 1),
          alternatingBinomialPowerSum ℓ m 1 (n + 1) * hypersequence a (r + m + 1) n ∧
      ∑ k ∈ range (n + 1), (k : ℂ) ^ ℓ * hypersequence a r k =
        ∑ j ∈ range (ℓ + 1), (ℓ.choose j : ℂ) *
          (∑ m ∈ range (j + 1), (-1) ^ m * (m.factorial : ℂ) * (Nat.stirlingSecond j m : ℂ) *
            hypersequence a (r + m + 1) n) * ((n : ℂ) + 1) ^ (ℓ - j) := by
  have hmain (d s : ℕ) :
      ∑ k ∈ range (n + 1), (k : ℂ) ^ d * hypersequence a s k =
        ∑ m ∈ range (d + 1),
          alternatingBinomialPowerSum d m 1 (n + 1) * hypersequence a (s + m + 1) n := by
    let y : ℂ := (n : ℂ) + 1
    let c (j m : ℕ) := alternatingBinomialPowerSum j m 1 y
    change _ = ∑ m ∈ range (d + 1), c d m * hypersequence a (s + m + 1) n
    induction d using Nat.strong_induction_on generalizing s with
    | ind d ih =>
      let A (m : ℕ) := hypersequence a (s + m + 1) n
      let f (m j : ℕ) : ℂ := (d.choose j : ℂ) * c j m * A (m + 1)
      have hc₀ : c d 0 = y ^ d := (alternatingBinomialPowerSum_small_cases 1 y d 0).1
      have hc (m : ℕ) : c d (m + 1) = -∑ j ∈ Ico m d, (d.choose j : ℂ) * c j m := by
        simpa only [c, one_pow, mul_one] using
          (alternatingBinomialPowerSum_recurrences 1 y d m).2.2.1
      -- Group the lower-degree terms by hypersequence generation.
      calc
        _ = y ^ d * A 0 - ∑ j ∈ range d, ∑ m ∈ range (j + 1), f m j := by
          rw [sum_pow_mul_hypersequence_recurrence]
          congr 1
          refine sum_congr rfl fun j hj => ?_
          rw [ih j (mem_range.mp hj) (s + 1), mul_sum]
          refine sum_congr rfl fun m _ => ?_
          simp only [f, c, y, A, mul_assoc, Nat.add_right_comm s 1 m, ← Nat.add_assoc]
        _ = y ^ d * A 0 - ∑ m ∈ range d, ∑ j ∈ Ico m d, f m j := by
          congr 1
          symm
          simpa only [Nat.Ico_zero_eq_range] using sum_Ico_Ico_comm 0 d f
        _ = c d 0 * A 0 + ∑ m ∈ range d, c d (m + 1) * A (m + 1) := by
          rw [← hc₀, sub_eq_add_neg, ← sum_neg_distrib]
          congr 1
          refine sum_congr rfl fun m _ => ?_
          rw [hc, neg_mul, sum_mul]
        _ = _ := by rw [sum_range_succ']; exact add_comm _ _
  refine ⟨hmain ℓ r, (hmain ℓ r).trans ?_⟩
  let y : ℂ := (n : ℂ) + 1
  let A (m : ℕ) := hypersequence a (r + m + 1) n
  let f (m j : ℕ) : ℂ := (ℓ.choose j : ℂ) * (-1) ^ m * (m.factorial : ℂ) *
    (Nat.stirlingSecond j m : ℂ) * y ^ (ℓ - j) * A m
  -- Expand the coefficients by Stirling numbers, then interchange the triangular indices.
  calc
    _ = ∑ m ∈ range (ℓ + 1), ∑ j ∈ Ico m (ℓ + 1), f m j := by
      refine sum_congr rfl fun m _ => ?_
      rw [(alternatingBinomialPowerSum_eq_sum_stirlingSecond 1 y ℓ m).1, sum_mul,
        Ico_add_one_right_eq_Icc]
      simp only [one_pow, mul_one, f, A]
    _ = ∑ j ∈ range (ℓ + 1), ∑ m ∈ range (j + 1), f m j := by
      simpa only [Nat.Ico_zero_eq_range] using sum_Ico_Ico_comm 0 (ℓ + 1) f
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun m _ => ?_
      dsimp only [f, A, y]
      ac_rfl

/-- **Power-weighted sums of a sequence via its hypersequences.** Let $a$ be a sequence of complex
numbers, let $a^{(r)}_n$ denote its hypersequence of generation $r$, let
$p_{\ell,m}(x, y) = \sum_{i=0}^{m} (-1)^i \binom{m}{i} (ix + y)^\ell$ be the alternating binomial
power sum, and let $S(j, m)$ denote the Stirling numbers of the second kind. Then for all
natural numbers $\ell$ and $n$, with the convention $0^0 = 1$,
$$\sum_{k=0}^{n} k^\ell a_k = \sum_{m=0}^{\ell} p_{\ell,m}(1, n + 1)\, a^{(m+1)}_n$$
and
$$\sum_{k=0}^{n} k^\ell a_k = \sum_{j=0}^{\ell} \binom{\ell}{j}
\Bigl(\sum_{m=0}^{j} (-1)^m\, m!\, S(j, m)\, a^{(m+1)}_n\Bigr) (n + 1)^{\ell-j}.$$

This is the case $r = 0$ of the corresponding identity for $\sum_{k=0}^{n} k^\ell a^{(r)}_k$.

Source: Daniele Parisse, *On Hypersequences of an Arbitrary Sequence and Their Weighted Sums*,
INTEGERS 24 (2024), Article A70, Corollary 3 (`integers-2024-A70-cor-3`). -/
public theorem sum_pow_mul_eq (a : ℕ → ℂ) (ℓ n : ℕ) :
    ∑ k ∈ range (n + 1), (k : ℂ) ^ ℓ * a k =
        ∑ m ∈ range (ℓ + 1), alternatingBinomialPowerSum ℓ m 1 (n + 1) * hypersequence a (m + 1) n ∧
      ∑ k ∈ range (n + 1), (k : ℂ) ^ ℓ * a k =
        ∑ j ∈ range (ℓ + 1), (ℓ.choose j : ℂ) *
          (∑ m ∈ range (j + 1), (-1) ^ m * (m.factorial : ℂ) * (Nat.stirlingSecond j m : ℂ) *
            hypersequence a (m + 1) n) * ((n : ℂ) + 1) ^ (ℓ - j) := by
  simpa only [hypersequence_zero, Nat.zero_add] using sum_pow_mul_hypersequence_eq a ℓ n 0

private theorem sum_pow_mul_fib_recurrence_eq (a : ℕ → ℂ)
    (ha : ∀ j, a (j + 2) = a (j + 1) + a j) (ℓ n : ℕ) :
    ∑ k ∈ range (n + 1), (k : ℂ) ^ ℓ * a k =
      ∑ m ∈ range (ℓ + 1), alternatingBinomialPowerSum ℓ m 1 (n + 1) * a (n + 2 * (m + 1)) -
        ∑ m ∈ range (ℓ + 1), alternatingBinomialPowerSum ℓ m 1 1 * a (2 * (m + 1)) +
        a 0 * 0 ^ ℓ := by
  let p (m : ℕ) (y : ℂ) := alternatingBinomialPowerSum ℓ m 1 y
  let R (j : ℕ) := ∑ m ∈ range (ℓ + 1), p m (j + 1) * a (j + 2 * (m + 1))
  have hstep (j : ℕ) : R (j + 1) - R j = ((j + 1 : ℕ) : ℂ) ^ ℓ * a (j + 1) := by
    let f (m : ℕ) := p m (j + 1) * a (j + 2 * m + 1)
    have hterm (m : ℕ) :
        p m (((j + 1 : ℕ) : ℂ) + 1) * a (j + 1 + 2 * (m + 1)) -
          p m (j + 1) * a (j + 2 * (m + 1)) = f m - f (m + 1) := by
      have hp : p m (((j + 1 : ℕ) : ℂ) + 1) = p m (j + 1) - p (m + 1) (j + 1) := by
        simp only [p, Nat.cast_add, Nat.cast_one, ← add_comm (1 : ℂ) ((j : ℂ) + 1)]
        rw [(alternatingBinomialPowerSum_recurrences 1 (j + 1) ℓ m).1, sub_sub_cancel]
      have hnext : j + 1 + 2 * (m + 1) = (j + 2 * m + 1) + 2 := by omega
      have hshift : j + 2 * (m + 1) + 1 = (j + 2 * m + 1) + 2 := by omega
      have hprev : j + 2 * (m + 1) = (j + 2 * m + 1) + 1 := by omega
      dsimp only [f]
      rw [hp, hnext, hshift, hprev, ha]
      ring
    calc
      R (j + 1) - R j = ∑ m ∈ range (ℓ + 1), (f m - f (m + 1)) := by
        simp only [R, ← sum_sub_distrib]
        exact sum_congr rfl fun m _ => hterm m
      _ = f 0 - f (ℓ + 1) := sum_range_sub' f (ℓ + 1)
      _ = _ := by
        simp only [f, p, (alternatingBinomialPowerSum_small_cases 1 (j + 1) ℓ 0).1,
          (alternatingBinomialPowerSum_eq_sum_stirlingSecond 1 (j + 1) ℓ (ℓ + 1)).2.1
            (Nat.lt_succ_self ℓ), mul_zero, Nat.add_zero, zero_mul, sub_zero,
          Nat.cast_add, Nat.cast_one]
  suffices h : ∑ k ∈ range (n + 1), (k : ℂ) ^ ℓ * a k = R n - R 0 + a 0 * 0 ^ ℓ by
    simpa only [R, p, Nat.cast_zero, zero_add, Nat.zero_add] using h
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
    rw [sum_range_succ, ih, ← hstep n]
    abel

/-- **Power-weighted sums of Fibonacci numbers.** Let $F_k$ denote the Fibonacci numbers and let
$p_{\ell,m}(x, y) = \sum_{i=0}^{m} (-1)^i \binom{m}{i} (ix + y)^\ell$ be the alternating binomial
power sum. Then for all natural numbers $\ell$ and $n$, with the convention $0^0 = 1$,
$$\sum_{k=0}^{n} k^\ell F_k = \sum_{m=0}^{\ell} p_{\ell,m}(1, n + 1)\, F_{n+2(m+1)} -
\sum_{m=0}^{\ell} p_{\ell,m}(1, 1)\, F_{2(m+1)}.$$

The paper's conjecture on the constant term, stated after this theorem, is not included.

Source: Daniele Parisse, *On Hypersequences of an Arbitrary Sequence and Their Weighted Sums*,
INTEGERS 24 (2024), Article A70, Theorem 10, Equation (4.7) (`integers-2024-A70-thm-10`). -/
public theorem sum_pow_mul_fib_eq (ℓ n : ℕ) :
    ∑ k ∈ range (n + 1), (k : ℂ) ^ ℓ * Nat.fib k =
      ∑ m ∈ range (ℓ + 1), alternatingBinomialPowerSum ℓ m 1 (n + 1) * Nat.fib (n + 2 * (m + 1)) -
        ∑ m ∈ range (ℓ + 1), alternatingBinomialPowerSum ℓ m 1 1 * Nat.fib (2 * (m + 1)) := by
  have hrec (j : ℕ) : (Nat.fib (j + 2) : ℂ) =
      (Nat.fib (j + 1) : ℂ) + (Nat.fib j : ℂ) := by
    rw [Nat.fib_add_two, Nat.cast_add, add_comm]
  simpa only [Nat.fib_zero, Nat.cast_zero, zero_mul, add_zero] using
    sum_pow_mul_fib_recurrence_eq (fun j => (Nat.fib j : ℂ)) hrec ℓ n

/-- **Power-weighted sums of Lucas numbers.** Let $L_k$ denote the Lucas numbers, so $L_0 = 2$,
$L_1 = 1$ and $L_{k+2} = L_{k+1} + L_k$, and let
$p_{\ell,m}(x, y) = \sum_{i=0}^{m} (-1)^i \binom{m}{i} (ix + y)^\ell$ be the alternating binomial
power sum. Then for all natural numbers $\ell$ and $n$, with the convention $0^0 = 1$,
$$\sum_{k=0}^{n} k^\ell L_k = \sum_{m=0}^{\ell} p_{\ell,m}(1, n + 1)\, L_{n+2(m+1)} -
\sum_{m=0}^{\ell} p_{\ell,m}(1, 1)\, L_{2(m+1)} + L_0 \cdot 0^\ell.$$

The paper's conjecture on the constant term, stated after this theorem, is not included.

Source: Daniele Parisse, *On Hypersequences of an Arbitrary Sequence and Their Weighted Sums*,
INTEGERS 24 (2024), Article A70, Theorem 11, Equation (4.9) (`integers-2024-A70-thm-11`). -/
public theorem sum_pow_mul_lucas_eq (ℓ n : ℕ) :
    ∑ k ∈ range (n + 1), (k : ℂ) ^ ℓ * lucasNumber k =
      ∑ m ∈ range (ℓ + 1),
          alternatingBinomialPowerSum ℓ m 1 (n + 1) * lucasNumber (n + 2 * (m + 1)) -
        ∑ m ∈ range (ℓ + 1), alternatingBinomialPowerSum ℓ m 1 1 * lucasNumber (2 * (m + 1)) +
        lucasNumber 0 * 0 ^ ℓ := by
  have hrec (j : ℕ) : (lucasNumber (j + 2) : ℂ) =
      (lucasNumber (j + 1) : ℂ) + (lucasNumber j : ℂ) := by
    rw [lucasNumber_add_two, Nat.cast_add]
  exact sum_pow_mul_fib_recurrence_eq (fun j => (lucasNumber j : ℂ)) hrec ℓ n

end MetaMathlibExt
