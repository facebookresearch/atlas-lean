/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.KnuthTwoParameterGammaBinomialTransform
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# A polynomial identity for two gamma-binomial parameters

Expand the same polynomial in the two bases `1 + t` and `t`, then apply the two-parameter
binomial transform to its coefficients.
-/

open Finset

namespace MetaMathlibExt

/-- **A two-parameter polynomial identity for generalized central binomial coefficients.**
Write $\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\,\Gamma(a-b+1))$ for the generalized binomial
coefficient of complex numbers $a, b$. For every natural number $n$ and all complex numbers
$u, v, x$ with $\operatorname{Re} u > -1$ and $\operatorname{Re} v > -1$,
$$
\binom{v}{v/2} \sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} 2^{-2k} \binom{2k+u}{(2k+u)/2}
\binom{(2k+u+v)/2}{v/2}^{-1} (1-x)^{n-k}
= \binom{u}{u/2} \sum_{k=0}^{n} (-1)^{k} \binom{n}{k} 2^{-2k} \binom{2k+v}{(2k+v)/2}
\binom{(2k+u+v)/2}{u/2}^{-1} x^{n-k}.
$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 14 (`integers-2026-A19-thm-14`). -/
public theorem two_param_poly_gammaBinom_one_sub_pow (n : ℕ) (u v x : ℂ)
    (hu : -1 < u.re) (hv : -1 < v.re) :
    gammaBinom v (v / 2) *
        ∑ k ∈ range (n + 1),
          (-1) ^ (n - k) * (n.choose k : ℂ) / 2 ^ (2 * k) *
            gammaBinom (2 * k + u) ((2 * k + u) / 2) *
            (gammaBinom ((2 * k + u + v) / 2) (v / 2))⁻¹ * (1 - x) ^ (n - k) =
      gammaBinom u (u / 2) *
        ∑ k ∈ range (n + 1),
          (-1) ^ k * (n.choose k : ℂ) / 2 ^ (2 * k) *
            gammaBinom (2 * k + v) ((2 * k + v) / 2) *
            (gammaBinom ((2 * k + u + v) / 2) (u / 2))⁻¹ * x ^ (n - k) := by
  let f (k : ℕ) : ℂ := (n.choose k : ℂ) * (x - 1) ^ (n - k)
  let g (k : ℕ) : ℂ := (n.choose k : ℂ) * x ^ (n - k)
  have translated (t : ℂ) : ∑ k ∈ Icc 0 n, f k * (1 + t) ^ k =
      ∑ k ∈ Icc 0 n, g k * t ^ k := by
    simp only [← Nat.range_succ_eq_Icc_zero]
    calc
      _ = ((1 + t) + (x - 1)) ^ n := by
        rw [add_pow]; exact sum_congr rfl fun k _ => by dsimp [f]; ring
      _ = (t + x) ^ n := by ring
      _ = _ := by
        rw [add_pow]; exact sum_congr rfl fun k _ => by dsimp [g]; ring
  have h := sum_two_param_gammaBinom_of_binomial_poly_identity 0 n 0 n f g id id
    translated u v hu hv
  simp only [← Nat.range_succ_eq_Icc_zero, id_eq] at h
  rw [mul_sum, mul_sum]
  refine Eq.trans (sum_congr rfl fun k _ => ?_) (h.trans (sum_congr rfl fun k _ => ?_))
  · dsimp only [f]
    rw [show x - 1 = (-1 : ℂ) * (1 - x) by ring, mul_pow]
    ring
  · dsimp only [g]; ring

end MetaMathlibExt
