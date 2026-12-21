/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.KnuthBinomialTransformOdd
import Mathlib.Tactic.Ring

/-!
# The alternating odd-index central binomial transform

In an identity between finite sums in shifted and ordinary powers over `ℂ`, suppose the
shifted exponents are odd at even indices and even at odd indices of their summation interval.
Reflecting the variable exchanges the sums and introduces one sign per exponent. Applying the
odd-index transform to this reflected identity gives Adegoke's alternating formula for complex
parameters `v` with `-1 < v.re`. The parity hypotheses are needed only on the summation interval.

## References

* Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related Sums*,
  INTEGERS 26 (2026), Article A19, pp. 1–24: Theorem 11, part 2, equation (39) (p. 13),
  obtained from equation (37) by the reflection on p. 14.
  https://math.colgate.edu/~integers/aa19/aa19.pdf
* I. Gradshteyn and I. Ryzhik, *Table of Integrals, Series, and Products*, 7th edition,
  Elsevier Academic Press, 2007, entry 3.621.5 (the beta integral credited in Adegoke's Lemma 1).

The proof uses `sum_gammaBinom_of_binomial_poly_identity_q_odd` in
`MathlibExt.Combinatorics.Enumerative.KnuthBinomialTransformOdd` for equation (37).
-/

namespace MetaMathlibExt

open Finset

/-- **Central binomial sums from a polynomial identity: left exponents odd at even indices.**
Write $\binom{u}{w} = \Gamma(u+1)/(\Gamma(w+1)\Gamma(u-w+1))$ for the generalized binomial
coefficient of complex $u$, $w$. Let $s, n, m, r$ be natural numbers, let $f, g$ be
complex-valued functions and $p, q$ natural-number-valued functions on the natural numbers, and
suppose that for every complex $t$,
$$
\sum_{k=s}^{n} f(k) (1+t)^{p(k)} = \sum_{k=m}^{r} g(k) t^{q(k)}.
$$
Suppose also that $p(2j)$ is odd whenever $s \le 2j \le n$, and $p(2j+1)$ is even whenever
$s \le 2j+1 \le n$. Then for every complex $v$ with $\operatorname{Re} v > -1$,
$$
\sum_{k=m}^{r} \frac{(-1)^{q(k)} g(k)}{2^{q(k)}} \binom{2q(k)+v}{(2q(k)+v)/2}
\binom{q(k)+v}{v/2}^{-1}
= \sum_{k=\lfloor (s+2)/2 \rfloor}^{\lfloor (n+1)/2 \rfloor}
\frac{(-1)^{p(2k-1)} f(2k-1)}{2^{p(2k-1)}}
\binom{p(2k-1)}{p(2k-1)/2} \binom{(p(2k-1)+v)/2}{v/2}^{-1}.
$$

This is equation (39) of the source.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 11, part 2 (`integers-2026-A19-thm-11`). -/
public theorem sum_gammaBinom_of_binomial_poly_identity_p_odd (s n m r : ℕ)
    (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (hp_odd : ∀ j, 2 * j ∈ Icc s n → Odd (p (2 * j)))
    (hp_even : ∀ j, 2 * j + 1 ∈ Icc s n → Even (p (2 * j + 1)))
    (v : ℂ) (hv : -1 < v.re) :
    ∑ k ∈ Icc m r,
        g k * (-1) ^ q k / 2 ^ q k * gammaBinom (2 * q k + v) ((2 * q k + v) / 2) *
          (gammaBinom (q k + v) (v / 2))⁻¹ =
      ∑ k ∈ Icc ((s + 2) / 2) ((n + 1) / 2),
        (-1) ^ p (2 * k - 1) * f (2 * k - 1) / 2 ^ p (2 * k - 1) *
          gammaBinom (p (2 * k - 1)) ((p (2 * k - 1) : ℂ) / 2) *
          (gammaBinom ((p (2 * k - 1) + v) / 2) (v / 2))⁻¹ := by
  refine sum_gammaBinom_of_binomial_poly_identity_q_odd m r s n
    (fun k ↦ g k * (-1) ^ q k) (fun k ↦ (-1) ^ p k * f k) q p ?_ hp_odd hp_even v hv
  intro t
  have h := (hP (-(1 + t))).symm
  rw [show 1 + -(1 + t) = (-1 : ℂ) * t by ring,
    show -(1 + t) = (-1 : ℂ) * (1 + t) by ring] at h
  simpa only [mul_pow, mul_assoc, mul_left_comm] using h

end MetaMathlibExt
