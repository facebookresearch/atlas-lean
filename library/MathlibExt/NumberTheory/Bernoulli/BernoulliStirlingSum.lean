/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Bernoulli
public import MathlibExt.Combinatorics.Enumerative.SignedStirlingFirst
import MathlibExt.NumberTheory.Bernoulli.BernoulliPolynomialFallingFactorial
import MathlibExt.NumberTheory.Bernoulli.KanekoBernoulliStirling
import MathlibExt.NumberTheory.Bernoulli.StirlingInversion

/-!
# Bernoulli numbers via Stirling numbers of the second kind

Farhi's formula expresses each Bernoulli number as an alternating sum of weighted Stirling numbers.
For $1 \le k \le n$, the unshifted convolution of the second-kind Stirling row with the signed
first-kind column, weighted by reciprocal indices, is $\binom{n}{k}B_{n-k}/n$ plus a Kronecker
delta at $k=n-1$.

## References

- Bakir Farhi, *Formulas Involving Bernoulli and Stirling Numbers of Both Kinds*,
  Journal of Integer Sequences 28 (2025), Article 25.2.6, pp. 1–16, Lemma 3 and Corollaries 7, 9
  and 10. The proof of Corollary 10 (p. 8) uses Corollary 7, recurrence (4) and orthogonality (6).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Farhi/farhi26.pdf
- J. Quaintance and H. W. Gould, *Combinatorial Identities for Stirling Numbers: The Unpublished
  Notes of H. W. Gould*, World Scientific, 2016, §15, p. 215, Formula (15.35), cited by Farhi
  for Corollary 10.
- J. L. Cereceda, *A note on the coefficients of power sums of arithmetic progressions*,
  Miskolc Math. Notes 23 (2022), pp. 551–557, cited by Farhi for Corollary 10.
-/

namespace MathlibExt.NumberTheory.BernoulliSecondKindWanted

/-- **Bernoulli numbers via Stirling numbers of the second kind.** Let $B_m$ be the Bernoulli
numbers (with $B_1 = -1/2$) and $S(m, j)$ the Stirling numbers of the second kind. For every
natural number $n$,
$$B_n = \sum_{i=0}^{n} (-1)^i \, \frac{i!}{i+1} \, S(n, i).$$

Source: Bakir Farhi, "Formulas Involving Bernoulli and
Stirling Numbers of Both Kinds", Corollary 9. -/
public theorem bernoulli_eq_sum_stirlingSecond (n : ℕ) :
    bernoulli n =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℚ) ^ i *
        ((i.factorial : ℚ) / (i + 1)) *
        (Nat.stirlingSecond n i : ℚ) := by
  rw [MetaMathlibExt.kaneko_bernoulli_stirling_sum, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.add_comm 1, Nat.cast_add, Nat.cast_one]
  exact Finset.sum_congr rfl fun i _ => by ring

open Finset MetaMathlibExt in
/-- **Unshifted Stirling convolution formula for Bernoulli numbers.** For natural numbers $k$
and $n$ with $1 \le k \le n$, write $S(m,j)$ for the Stirling numbers of the second kind,
$s(m,j)$ for the signed Stirling numbers of the first kind, and $B_m$ for the Bernoulli numbers
with $B_1 = -\tfrac12$. Then, in $\mathbb{Q}$,
$$
\sum_{i=k}^{n} \frac{S(n,i)\, s(i,k)}{i} = \frac{1}{n} \binom{n}{k} B_{n-k} + \delta_{n-1,k},
$$
where $\delta_{n-1,k}$ is $1$ if $k = n - 1$ and $0$ otherwise.

Source: Bakir Farhi, "Formulas Involving Bernoulli and
Stirling Numbers of Both Kinds", Corollary 10. -/
public theorem sum_stirlingSecond_signed_div_delta (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Finset.Icc k n,
        (Nat.stirlingSecond n i : ℚ) *
          (MetaMathlibExt.signedStirlingFirst i k : ℚ) / i =
      (1 / (n : ℚ)) * (Nat.choose n k : ℚ) * bernoulli (n - k) +
        (if n - 1 = k then 1 else 0) := by
  have hn : 1 ≤ n := hk.trans hkn
  -- The other term in the second-kind recurrence is the inverse transform of a column.
  have hInv := (stirling_inversion_iff (fun i => (signedStirlingFirst i k : ℚ))
    (fun i => if i = k then 1 else 0)).mp (by
      intro i
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      by_cases h : k ≤ i
      · simp [h]
      · simp [h, signedStirlingFirst_eq_zero_of_lt (Nat.lt_of_not_ge h)]) (n - 1)
  let f (i : ℕ) : ℚ := (Nat.stirlingSecond (n - 1) i : ℚ) * (signedStirlingFirst i k : ℚ)
  have hdelta : (∑ i ∈ Finset.Icc k n, f i) = (if n - 1 = k then 1 else 0) := by
    rw [hInv]
    change (∑ i ∈ Finset.Icc k n, f i) = ∑ i ∈ Finset.range ((n - 1) + 1), f i
    calc
      _ = ∑ i ∈ Finset.range (n + 1), f i := by
        apply Finset.sum_subset (fun i hi => Finset.mem_range_succ_iff.mpr (Finset.mem_Icc.mp hi).2)
        intro i hi hnot
        have hlt : i < k := by
          simp only [Finset.mem_range_succ_iff, Finset.mem_Icc] at hi hnot
          omega
        simp [f, signedStirlingFirst_eq_zero_of_lt hlt]
      _ = _ := by
        rw [Nat.sub_add_cancel hn, Finset.sum_range_succ]
        simp [f, Nat.stirlingSecond_eq_zero_of_lt (by omega : n - 1 < n)]
  calc
    _ = (∑ i ∈ Finset.Icc k n,
        (Nat.stirlingSecond (n - 1) (i - 1) : ℚ) * (signedStirlingFirst i k : ℚ) / i) +
        ∑ i ∈ Finset.Icc k n, f i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 := hk.trans (Finset.mem_Icc.mp hi).1
      have hrec := Nat.stirlingSecond_succ_succ (n - 1) (i - 1)
      rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hi1] at hrec
      rw [hrec]
      push_cast
      dsimp only [f]
      have hiq : (i : ℚ) ≠ 0 := by positivity
      field_simp
      ring
    _ = _ := by rw [sum_stirlingSecond_signed_div n k hk hkn, hdelta]

end MathlibExt.NumberTheory.BernoulliSecondKindWanted
