/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.HalfAngleBetaIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A reciprocal gamma-binomial transform of a polynomial identity

For a polynomial identity with natural exponents in the bases `1 + t` and `t`, substituting
`-x` and integrating against `x ^ u * (1 - x) ^ v` on `[0, 1]` gives a reciprocal
binomial identity when `-1 < u.re` and `-1 < v.re`. Applying the transform to the binomial
expansion of `(-(1 + t) + 1) ^ n` for a natural number `n` gives the alternating reciprocal sum.

## References

* Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related Sums*,
  INTEGERS 26 (2026), Article A19, pp. 1–24, Theorem 7 and equation (30) (p. 10),
  and Theorem 16 (p. 18). https://math.colgate.edu/~integers/aa19/aa19.pdf
-/

open Complex Finset MeasureTheory Set

namespace MetaMathlibExt

/-- **Beta integral as a reciprocal gamma-binomial coefficient.** If `a` and `b` both
have positive real part, then $B(a,b)=\binom{a+b-1}{b}^{-1}/b$.
This is equation (30) of Adegoke after shifting the two exponents by one. -/
public theorem betaIntegral_eq_inv_gammaBinom_div (a b : ℂ) (ha : 0 < a.re) (hb : 0 < b.re) :
    betaIntegral a b = (gammaBinom (a + b - 1) b)⁻¹ / b := by
  have hb₀ : b ≠ 0 := fun h => by simp [h] at hb
  have hab : Complex.Gamma (a + b) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    rw [Complex.add_re]; exact add_pos ha hb)
  rw [betaIntegral_eq_Gamma_mul_div a b ha hb, gammaBinom, sub_add_cancel,
    show a + b - 1 - b + 1 = a by ring, Complex.Gamma_add_one b hb₀, inv_div]
  field_simp

/-- **Reciprocal binomial transform of a polynomial identity.** Let $s, n, m, r$ be natural
numbers, $f, g : \mathbb{N} \to \mathbb{C}$ and $p, q : \mathbb{N} \to \mathbb{N}$ such that
$\sum_{k=s}^{n} f(k) (1+t)^{p(k)} = \sum_{k=m}^{r} g(k) t^{q(k)}$ for every complex $t$. Then
for all complex numbers $u, v$ with $\operatorname{Re} u > -1$ and $\operatorname{Re} v > -1$,

$$
\sum_{k=s}^{n} f(k) \binom{p(k)+u+v+1}{u+1}^{-1}
= \frac{u+1}{v+1} \sum_{k=m}^{r} (-1)^{q(k)} g(k) \binom{q(k)+u+v+1}{v+1}^{-1},
$$

where $\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex numbers $a, b$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 7 (`integers-2026-A19-thm-7`). -/
public theorem sum_inv_gammaBinom_of_binomial_poly_identity (s n m r : ℕ)
    (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (u v : ℂ) (hu : -1 < u.re) (hv : -1 < v.re) :
    ∑ k ∈ Icc s n, f k * (gammaBinom (p k + u + v + 1) (u + 1))⁻¹ =
      (u + 1) / (v + 1) *
        ∑ k ∈ Icc m r, (-1) ^ q k * g k * (gammaBinom (q k + u + v + 1) (v + 1))⁻¹ := by
  let L (k : ℕ) (x : ℝ) := f k * ((x : ℂ) ^ u * (1 - (x : ℂ)) ^ (v + p k))
  let R (k : ℕ) (x : ℝ) := (-1 : ℂ) ^ q k * g k * ((x : ℂ) ^ (u + q k) * (1 - (x : ℂ)) ^ v)
  have hu' : 0 < (u + 1).re := by rw [add_re, one_re]; linarith
  have hv' : 0 < (v + 1).re := by rw [add_re, one_re]; linarith
  have hshift (z : ℂ) (hz : 0 < (z + 1).re) (k : ℕ) : 0 < (z + (k : ℂ) + 1).re := by
    simp only [add_re, natCast_re, one_re] at hz ⊢
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hL (k : ℕ) : IntervalIntegrable (L k) volume 0 1 := by
    have h := betaIntegral_convergent hu' (hshift v hv' (p k))
    simpa only [L, add_sub_cancel_right] using h.const_mul (f k)
  have hR (k : ℕ) : IntervalIntegrable (R k) volume 0 1 := by
    have h := betaIntegral_convergent (hshift u hu' (q k)) hv'
    simpa only [R, add_sub_cancel_right] using h.const_mul ((-1 : ℂ) ^ q k * g k)
  have hLeval (k : ℕ) :
      (∫ x in (0 : ℝ)..1, (x : ℂ) ^ u * (1 - (x : ℂ)) ^ (v + p k)) =
        (gammaBinom (p k + u + v + 1) (u + 1))⁻¹ / (u + 1) := by
    have h := betaIntegral_eq_inv_gammaBinom_div (v + p k + 1) (u + 1) (hshift v hv' _) hu'
    rw [← betaIntegral_symm, show v + p k + 1 + (u + 1) - 1 = p k + u + v + 1 by ring] at h
    simpa only [betaIntegral, add_sub_cancel_right] using h
  have hReval (k : ℕ) :
      (∫ x in (0 : ℝ)..1, (x : ℂ) ^ (u + q k) * (1 - (x : ℂ)) ^ v) =
        (gammaBinom (q k + u + v + 1) (v + 1))⁻¹ / (v + 1) := by
    have h := betaIntegral_eq_inv_gammaBinom_div (u + q k + 1) (v + 1) (hshift u hu' _) hv'
    rw [show u + q k + 1 + (v + 1) - 1 = q k + u + v + 1 by ring] at h
    simpa only [betaIntegral, add_sub_cancel_right] using h
  have hpoint : EqOn (fun x => ∑ k ∈ Icc s n, L k x) (fun x => ∑ k ∈ Icc m r, R k x) (Ioo 0 1) := by
    intro x hx
    have hx₀ : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    have hx₁ : (1 : ℂ) - x ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx.2.ne')
    let weight := (x : ℂ) ^ u * (1 - (x : ℂ)) ^ v
    have h := congrArg (fun y : ℂ => weight * y) (hP (-(x : ℂ)))
    change weight * (∑ k ∈ Icc s n, _) = weight * (∑ k ∈ Icc m r, _) at h
    rw [Finset.mul_sum, Finset.mul_sum] at h
    calc
      (∑ k ∈ Icc s n, L k x) = ∑ k ∈ Icc s n, weight * (f k * (1 + -(x : ℂ)) ^ p k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [L, weight]
        rw [Complex.cpow_add _ _ hx₁, Complex.cpow_natCast, ← sub_eq_add_neg]
        ring
      _ = ∑ k ∈ Icc m r, weight * (g k * (-(x : ℂ)) ^ q k) := h
      _ = ∑ k ∈ Icc m r, R k x := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [R, weight]
        rw [Complex.cpow_add _ _ hx₀, Complex.cpow_natCast, ← neg_one_mul (x : ℂ), mul_pow]
        ring
  have hI := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) (zero_le_one (α := ℝ)) hpoint
  rw [intervalIntegral.integral_finsetSum (fun k _ => hL k),
    intervalIntegral.integral_finsetSum (fun k _ => hR k)] at hI
  simp only [L, R, intervalIntegral.integral_const_mul, hLeval, hReval, ← mul_div_assoc,
    ← Finset.sum_div] at hI
  have hU : u + 1 ≠ 0 := fun h => by simp [h] at hu'
  calc
    _ = (∑ k ∈ Icc m r, (-1) ^ q k * g k * (gammaBinom (q k + u + v + 1) (v + 1))⁻¹) /
        (v + 1) * (u + 1) := (div_eq_iff hU).mp hI
    _ = _ := by ring

/-- **Alternating sum of reciprocal generalized binomial coefficients.** For every natural
number $n$ and all complex numbers $u, v$ with $\operatorname{Re} u > -1$ and
$\operatorname{Re} v > -1$,

$$
\sum_{k=0}^{n} (-1)^k \binom{n}{k} \binom{k+u+v+1}{u+1}^{-1}
= \frac{u+1}{v+1} \binom{n+u+v+1}{v+1}^{-1},
$$

where $\binom{n}{k}$ is the ordinary binomial coefficient and otherwise
$\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex numbers $a, b$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 16 (`integers-2026-A19-thm-16`). -/
public theorem sum_neg_one_pow_choose_inv_gammaBinom (n : ℕ) (u v : ℂ)
    (hu : -1 < u.re) (hv : -1 < v.re) :
    ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℂ) * (gammaBinom (k + u + v + 1) (u + 1))⁻¹ =
      (u + 1) / (v + 1) * (gammaBinom (n + u + v + 1) (v + 1))⁻¹ := by
  have hP (t : ℂ) :
      ∑ k ∈ Icc 0 n, ((-1 : ℂ) ^ k * (n.choose k : ℂ)) * (1 + t) ^ k =
        ∑ _ ∈ Icc (0 : ℕ) 0, (-1 : ℂ) ^ n * t ^ n := by
    rw [← Nat.range_succ_eq_Icc_zero n, Finset.Icc_self, sum_singleton]
    calc
      _ = ∑ k ∈ range (n + 1), (-(1 + t)) ^ k * 1 ^ (n - k) * (n.choose k : ℂ) := by
        refine sum_congr rfl fun k _ => ?_
        rw [neg_eq_neg_one_mul (1 + t), mul_pow, one_pow, mul_one]
        ac_rfl
      _ = _ := by
        rw [← add_pow, show -(1 + t) + 1 = -t by ring, neg_eq_neg_one_mul t, mul_pow]
  have h := sum_inv_gammaBinom_of_binomial_poly_identity 0 n 0 0
    (fun k => (-1) ^ k * (n.choose k : ℂ)) (fun _ => (-1) ^ n) id (fun _ => n) hP u v hu hv
  simpa [← Nat.range_succ_eq_Icc_zero n, ← mul_pow] using h

end MetaMathlibExt
