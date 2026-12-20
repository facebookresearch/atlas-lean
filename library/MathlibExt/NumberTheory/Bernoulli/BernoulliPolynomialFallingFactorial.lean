/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import MathlibExt.Combinatorics.Enumerative.SignedStirlingFirst
import MathlibExt.NumberTheory.Bernoulli.StirlingHarmonic

/-!
# Bernoulli polynomials in the falling-factorial basis

For every natural number `n`, the rational Bernoulli polynomial, with `B₁ = -1/2`,
is its constant term plus a sum of falling factorials with coefficients given by
Stirling numbers of the second kind. For positive `n` the proof recovers the nonconstant
part from an existing formula for the discrete antiderivative of `X^(n - 1)`.
For `1 ≤ k ≤ n`, extracting the coefficient of `X ^ k` gives a shifted Stirling
convolution for the Bernoulli number `B_(n-k)`.

## References

* Bakir Farhi, *Formulas Involving Bernoulli and Stirling Numbers of Both Kinds*,
  Journal of Integer Sequences 28 (2025), Article 25.2.6, pp. 1–16,
  Theorem 1 and Corollary 7 (p. 7), https://cs.uwaterloo.ca/journals/JIS/VOL28/Farhi/farhi26.pdf.
* Hans Rademacher, *Topics in Analytic Number Theory*, Grundlehren der mathematischen
  Wissenschaften 169, Springer-Verlag, 1973, Chapter 1, §2, pp. 4–6, Formula (2.2),
  cited by Farhi for the falling-factorial expression.
* Jocelyn Quaintance and H. W. Gould, *Combinatorial Identities for Stirling Numbers: The
  Unpublished Notes of H W Gould*, World Scientific, 2016, §15, p. 217, Formula (15.41),
  and José L. Cereceda, *A Note on the Coefficients of Power Sums of Arithmetic Progressions*,
  Miskolc Mathematical Notes 23 (2022), pp. 551–557, cited by Farhi for the convolution.
* `MathlibExt.NumberTheory.Bernoulli.StirlingHarmonic`: the polynomial expansion uses
  `MetaMathlibExt.sum_stirlingSecond_descPochhammer_div`; the convolution uses
  `MetaMathlibExt.coeff_descPochhammer_rat`.
-/

namespace MathlibExt.NumberTheory.BernoulliSecondKindWanted

open Polynomial (C)

/-- **Bernoulli polynomials in the falling-factorial basis.** Let $B_m$ be the Bernoulli numbers
(with $B_1 = -1/2$), $B_n(X) = \sum_{i=0}^{n} \binom{n}{i} B_i X^{n-i}$ the Bernoulli
polynomials over $\mathbb{Q}$, $S(m, j)$ the Stirling numbers of the second kind and
$X^{\underline{k}} = X(X-1)\cdots(X-k+1)$ the falling factorial. For every natural number
$n$, in $\mathbb{Q}[X]$,
$$B_n(X) = B_n + \sum_{k=1}^{n} \frac{n}{k} \, S(n-1, k-1) \, X^{\underline{k}}.$$

Source: Bakir Farhi, "Formulas Involving Bernoulli and
Stirling Numbers of Both Kinds", Theorem 1. -/
public theorem bernoulli_poly_eq (n : ℕ) :
    Polynomial.bernoulli n =
      Polynomial.C (bernoulli n) +
        ∑ k ∈ Finset.Icc 1 n, Polynomial.C
          ((n : ℚ) / k * (Nat.stirlingSecond (n - 1) (k - 1) : ℚ)) *
          descPochhammer ℚ k := by
  cases n with
  | zero => simp
  | succ n =>
    calc
      Polynomial.bernoulli (n + 1) =
          C (bernoulli (n + 1)) + C ((n : ℚ) + 1) *
            ∑ k ∈ Finset.range (n + 1),
              C ((Nat.stirlingSecond n k : ℚ) / ((k : ℚ) + 1)) *
                descPochhammer ℚ (k + 1) := by
        rw [MetaMathlibExt.sum_stirlingSecond_descPochhammer_div, ← mul_assoc, ← map_mul,
          mul_inv_cancel₀ (by positivity), map_one, one_mul,
          add_comm (C (bernoulli (n + 1))), sub_add_cancel]
      _ = _ := by
        congr 1
        rw [Finset.mul_sum, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_right, Nat.one_add, Nat.succ_sub_one, Nat.cast_succ]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, ← map_mul]
        congr 2
        ring

/-- **Shifted Stirling convolution formula for Bernoulli numbers.** For natural numbers $k$ and $n$
with $1 \le k \le n$, write $S(m,j)$ for the Stirling numbers of the second kind, $s(m,j)$ for
the signed Stirling numbers of the first kind, and $B_m$ for the Bernoulli numbers with
$B_1 = -\tfrac12$. Then, in $\mathbb{Q}$,
$$
\sum_{i=k}^{n} \frac{S(n-1,i-1)\, s(i,k)}{i} = \frac{1}{n} \binom{n}{k} B_{n-k}.
$$

Source: Bakir Farhi, "Formulas Involving Bernoulli and
Stirling Numbers of Both Kinds", Corollary 7. -/
public theorem sum_stirlingSecond_signed_div (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Finset.Icc k n,
        (Nat.stirlingSecond (n - 1) (i - 1) : ℚ) *
          (MetaMathlibExt.signedStirlingFirst i k : ℚ) / i =
      (1 / (n : ℚ)) * (Nat.choose n k : ℚ) * bernoulli (n - k) := by
  have hcoeff (i : ℕ) : (descPochhammer ℚ i).coeff k =
      (MetaMathlibExt.signedStirlingFirst i k : ℚ) := by
    rw [MetaMathlibExt.coeff_descPochhammer_rat, MetaMathlibExt.signedStirlingFirst_apply]
    push_cast
    rfl
  have hb := congrArg (fun p : Polynomial ℚ => p.coeff k) (bernoulli_poly_eq n)
  simp only [Polynomial.coeff_bernoulli, ite_eq_left hkn, Polynomial.coeff_add, Polynomial.coeff_C,
    ite_eq_right (show k ≠ 0 by omega), zero_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, hcoeff] at hb
  have hsub : Finset.Icc k n ⊆ Finset.Icc 1 n := fun i hi => by
    obtain ⟨hki, hin⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨hk.trans hki, hin⟩
  have h := calc
    bernoulli (n - k) * (n.choose k : ℚ) = _ := hb
    _ = (n : ℚ) * ∑ i ∈ Finset.Icc 1 n, (Nat.stirlingSecond (n - 1) (i - 1) : ℚ) *
          (MetaMathlibExt.signedStirlingFirst i k : ℚ) / i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = (n : ℚ) * ∑ i ∈ Finset.Icc k n, (Nat.stirlingSecond (n - 1) (i - 1) : ℚ) *
          (MetaMathlibExt.signedStirlingFirst i k : ℚ) / i := by
      congr 1
      symm
      refine Finset.sum_subset hsub (fun i hi hnot => ?_)
      have hik : i < k := lt_of_not_ge fun hki =>
        hnot (Finset.mem_Icc.mpr ⟨hki, (Finset.mem_Icc.mp hi).2⟩)
      simp [MetaMathlibExt.signedStirlingFirst_eq_zero_of_lt hik]
  have hn : (n : ℚ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  calc
    _ = (n : ℚ)⁻¹ * ((n : ℚ) * ∑ i ∈ Finset.Icc k n,
          (Nat.stirlingSecond (n - 1) (i - 1) : ℚ) *
            (MetaMathlibExt.signedStirlingFirst i k : ℚ) / i) := by
          rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    _ = _ := by
      rw [← h, one_div]
      ring

end MathlibExt.NumberTheory.BernoulliSecondKindWanted
