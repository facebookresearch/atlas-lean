/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.KnuthReciprocalGammaBinomialTransform
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# A polynomial identity for reciprocal generalized binomial coefficients

Expand the same polynomial in the two bases `1 + t` and `t`, then apply the reciprocal
binomial transform to its coefficients.
-/

open Finset

namespace MetaMathlibExt

private theorem shifted_binomial_expansions (n : ℕ) (x t : ℂ) :
    ∑ k ∈ range (n + 1), ((-1 : ℂ) ^ (n - k) * (n.choose k : ℂ) * (1 - x) ^ (n - k)) *
        (1 + t) ^ k = ∑ k ∈ range (n + 1), ((n.choose k : ℂ) * x ^ (n - k)) * t ^ k := by
  calc
    _ = ((1 + t) + (-(1 - x))) ^ n := by
      rw [add_pow]
      refine sum_congr rfl fun k _ => ?_
      rw [← neg_one_mul (1 - x), mul_pow]
      ring
    _ = (t + x) ^ n := by ring
    _ = _ := by
      rw [add_pow]
      exact sum_congr rfl fun k _ => by ring

/-- **Polynomial identity for reciprocal generalized binomial coefficients.** For every natural
number $n$ and all complex numbers $u, v, x$ with $\operatorname{Re} u > -1$ and
$\operatorname{Re} v > -1$,

$$
\sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} \binom{k+u+v+1}{u+1}^{-1} (1-x)^{n-k}
= \frac{u+1}{v+1} \sum_{k=0}^{n} (-1)^{k} \binom{n}{k} \binom{k+u+v+1}{v+1}^{-1} x^{n-k},
$$

where $\binom{n}{k}$ is the ordinary binomial coefficient and otherwise
$\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex numbers $a, b$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 12 (`integers-2026-A19-thm-12`). -/
public theorem sum_inv_gammaBinom_one_sub_pow (n : ℕ) (u v x : ℂ) (hu : -1 < u.re)
    (hv : -1 < v.re) :
    ∑ k ∈ range (n + 1),
        (-1) ^ (n - k) * (n.choose k : ℂ) * (gammaBinom (k + u + v + 1) (u + 1))⁻¹ *
          (1 - x) ^ (n - k) =
      (u + 1) / (v + 1) *
        ∑ k ∈ range (n + 1),
          (-1) ^ k * (n.choose k : ℂ) * (gammaBinom (k + u + v + 1) (v + 1))⁻¹ * x ^ (n - k) := by
  let f (k : ℕ) : ℂ := (-1) ^ (n - k) * (n.choose k : ℂ) * (1 - x) ^ (n - k)
  let g (k : ℕ) : ℂ := (n.choose k : ℂ) * x ^ (n - k)
  have hP (t : ℂ) : ∑ k ∈ Icc 0 n, f k * (1 + t) ^ k = ∑ k ∈ Icc 0 n, g k * t ^ k := by
    simpa only [← Nat.range_succ_eq_Icc_zero] using shifted_binomial_expansions n x t
  have h := sum_inv_gammaBinom_of_binomial_poly_identity 0 n 0 n f g id id hP u v hu hv
  simp only [id_eq, ← Nat.range_succ_eq_Icc_zero, f, g] at h
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

end MetaMathlibExt
