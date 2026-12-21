/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.KnuthGammaBernstein

/-!
# The even-index central binomial transform

Reflecting the polynomial identity exchanges the shifted and unshifted powers.
-/

namespace MetaMathlibExt

open Finset

/-- **Central binomial transform of a polynomial identity, even exponents at even indices.**
Let $s, n, m, r$ be natural numbers, $f, g : \mathbb{N} \to \mathbb{C}$ and
$p, q : \mathbb{N} \to \mathbb{N}$ such that
$\sum_{k=s}^{n} f(k) (1+t)^{p(k)} = \sum_{k=m}^{r} g(k) t^{q(k)}$ for every complex $t$.
Suppose that $q(2j)$ is even whenever $m \le 2j \le r$ and $q(2j+1)$ is odd whenever
$m \le 2j+1 \le r$. Then for every complex $v$ with $\operatorname{Re} v > -1$,

$$
\sum_{k=s}^{n} \frac{f(k)}{2^{p(k)}} \binom{2p(k)+v}{(2p(k)+v)/2} \binom{p(k)+v}{v/2}^{-1}
= \sum_{k=\lfloor (m+1)/2 \rfloor}^{\lfloor r/2 \rfloor} \frac{g(2k)}{2^{q(2k)}}
\binom{q(2k)}{q(2k)/2} \binom{(q(2k)+v)/2}{v/2}^{-1},
$$

where $\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex numbers $a, b$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 11, part 1 (`integers-2026-A19-thm-11`). -/
public theorem sum_gammaBinom_of_binomial_poly_identity_q_even (s n m r : ℕ)
    (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (hq_even : ∀ j, 2 * j ∈ Icc m r → Even (q (2 * j)))
    (hq_odd : ∀ j, 2 * j + 1 ∈ Icc m r → Odd (q (2 * j + 1)))
    (v : ℂ) (hv : -1 < v.re) :
    ∑ k ∈ Icc s n,
        f k / 2 ^ p k * gammaBinom (2 * p k + v) ((2 * p k + v) / 2) *
          (gammaBinom (p k + v) (v / 2))⁻¹ =
      ∑ k ∈ Icc ((m + 1) / 2) (r / 2),
        g (2 * k) / 2 ^ q (2 * k) * gammaBinom (q (2 * k)) ((q (2 * k) : ℂ) / 2) *
          (gammaBinom ((q (2 * k) + v) / 2) (v / 2))⁻¹ := by
  have hreflect (t : ℂ) :
      ∑ k ∈ Icc m r, (g k * (-1) ^ q k) * (1 + t) ^ q k =
        ∑ k ∈ Icc s n, (f k * (-1) ^ p k) * t ^ p k := by
    have h := (hP (-(1 + t))).symm
    simp only [show 1 + (-(1 + t)) = (-1 : ℂ) * t by ring] at h
    simpa only [show -(1 + t) = (-1 : ℂ) * (1 + t) by ring, mul_pow, mul_assoc] using h
  have cancelR (a : ℂ) (j : ℕ) : a * (-1) ^ j * (-1) ^ j = a := by
    rw [mul_assoc, ← mul_pow]
    simp
  have cancelL (a : ℂ) (j : ℕ) : (-1) ^ j * (a * (-1) ^ j) = a :=
    (mul_comm _ _).trans (cancelR a j)
  simpa only [cancelR, cancelL] using
    (sum_gammaBinom_of_binomial_poly_identity_p_even m r s n
      (fun k => g k * (-1) ^ q k) (fun k => f k * (-1) ^ p k) q p
      hreflect hq_even hq_odd v hv)

end MetaMathlibExt
