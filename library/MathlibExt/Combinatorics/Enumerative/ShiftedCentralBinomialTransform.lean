/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.HalfAngleBetaIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The shifted central binomial transform

Evaluate the polynomial identity at the ratio of the squared sine and cosine of a half-angle.
The hypotheses on the exponents guarantee integrability term by term, including when a
shifted exponent is negative. Evaluating the mixed integrals yields the two finite sums.
-/

open Complex Finset MeasureTheory
open Set (EqOn Ioo)

namespace MetaMathlibExt

private theorem shifted_complement (a b : ℂ) : gammaBinom a b = gammaBinom a (a - b) := by
  simp only [gammaBinom, sub_sub_cancel, mul_comm (Gamma (b + 1))]

private theorem central_factor_ne_zero (v : ℂ) (hv : -1 < v.re) : gammaBinom v (v / 2) ≠ 0 := by
  have h₁ : Gamma (v + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)
  have h₂ : Gamma (v / 2 + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    rw [add_re, div_ofNat_re, one_re]; linarith)
  simp only [gammaBinom, show v - v / 2 = v / 2 by ring]
  exact div_ne_zero h₁ (mul_ne_zero h₂ h₂)

/-- **Shifted central binomial transform of a polynomial identity.** Let $s, n, m, r$ be
natural numbers, $f, g : \mathbb{N} \to \mathbb{C}$ and $p, q : \mathbb{N} \to \mathbb{N}$
such that $\sum_{k=s}^{n} f(k) (1+t)^{p(k)} = \sum_{k=m}^{r} g(k) t^{q(k)}$ for every
complex $t$, and let $u, v$ be complex numbers with $\operatorname{Re} v > -1$,
$\operatorname{Re}(2(u-p(j))+v) > -1$ for $s \le j \le n$ and
$\operatorname{Re}(2(u-q(j))+v) > -1$ for $m \le j \le r$. Then

$$
\sum_{k=s}^{n} f(k)\, 2^{2p(k)} \binom{2(u-p(k))+v}{(2(u-p(k))+v)/2}
\binom{u-p(k)+v}{v/2}^{-1}
= \binom{v}{v/2}^{-1} \sum_{k=m}^{r} g(k) \binom{2(u-q(k))+v}{(2(u-q(k))+v)/2}
\binom{2q(k)+v}{(2q(k)+v)/2} \binom{u+v}{(2q(k)+v)/2}^{-1},
$$

where $\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex numbers $a, b$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 8 (`integers-2026-A19-thm-8`). -/
public theorem sum_gammaBinom_shift_of_binomial_poly_identity (s n m r : ℕ)
    (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (u v : ℂ) (hv : -1 < v.re) (hp : ∀ j ∈ Icc s n, -1 < (2 * (u - p j) + v).re)
    (hq : ∀ j ∈ Icc m r, -1 < (2 * (u - q j) + v).re) :
    ∑ k ∈ Icc s n,
        f k * 2 ^ (2 * p k) * gammaBinom (2 * (u - p k) + v) ((2 * (u - p k) + v) / 2) *
          (gammaBinom (u - p k + v) (v / 2))⁻¹ =
      (gammaBinom v (v / 2))⁻¹ *
        ∑ k ∈ Icc m r,
          g k * gammaBinom (2 * (u - q k) + v) ((2 * (u - q k) + v) / 2) *
            gammaBinom (2 * q k + v) ((2 * q k + v) / 2) *
            (gammaBinom (u + v) ((2 * q k + v) / 2))⁻¹ := by
  let C (x : ℝ) : ℂ := Real.cos (x / 2)
  let S (x : ℝ) : ℂ := Real.sin (x / 2)
  let a (j : ℕ) : ℂ := 2 * (u - j) + v
  let b (j : ℕ) : ℂ := 2 * j + v
  let L (k : ℕ) (x : ℝ) := f k * (C x ^ a (p k) * S x ^ v)
  let R (k : ℕ) (x : ℝ) := g k * (C x ^ a (q k) * S x ^ b (q k))
  let c : ℂ := (2 : ℂ) ^ (-2 * u - 2 * v) * Real.pi
  have ht : (2 : ℂ) ≠ 0 := by norm_num
  have hc : c ≠ 0 := mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl ht))
    (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hshift (j : ℕ) : -1 < (b j).re := by
    norm_num [b, add_re, mul_re]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hL (k) (hk : k ∈ Icc s n) : IntervalIntegrable (L k) volume 0 Real.pi :=
    (intervalIntegrable_cos_half_cpow_mul_sin_half_cpow _ _ (hp k hk) hv).const_mul _
  have hR (k) (hk : k ∈ Icc m r) : IntervalIntegrable (R k) volume 0 Real.pi :=
    (intervalIntegrable_cos_half_cpow_mul_sin_half_cpow _ _ (hq k hk) (hshift _)).const_mul _
  have hpt : EqOn (fun x => ∑ k ∈ Icc s n, L k x) (fun x => ∑ k ∈ Icc m r, R k x)
      (Ioo 0 Real.pi) := by
    intro x hx
    have hx₀ := hx.1
    have hxπ := hx.2
    have hS : S x ≠ 0 := ofReal_ne_zero.mpr
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
    have hC : C x ≠ 0 := ofReal_ne_zero.mpr
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
    have hsq : S x ^ 2 + C x ^ 2 = 1 := by
      dsimp only [S, C]; exact_mod_cast Real.sin_sq_add_cos_sq (x / 2)
    have hfrac : 1 + S x ^ 2 / C x ^ 2 = 1 / C x ^ 2 := by
      field_simp; linear_combination hsq
    have hcos (j : ℕ) : C x ^ a j = C x ^ (2 * u + v) / (C x ^ 2) ^ j := by
      dsimp only [a]
      rw [show 2 * (u - ↑j) + v = 2 * u + v - ((2 * j : ℕ) : ℂ) by push_cast; ring,
        cpow_sub _ _ hC, cpow_natCast, pow_mul]
    have hsin (j : ℕ) : S x ^ b j = (S x ^ 2) ^ j * S x ^ v := by
      dsimp only [b]
      rw [cpow_add _ _ hS, show 2 * (j : ℂ) = ((2 * j : ℕ) : ℂ) by push_cast; rfl,
        cpow_natCast, pow_mul]
    let w := C x ^ (2 * u + v) * S x ^ v
    have h := congrArg (fun z : ℂ => w * z) (hP (S x ^ 2 / C x ^ 2))
    change w * (∑ k ∈ Icc s n, _) = w * (∑ k ∈ Icc m r, _) at h
    rw [Finset.mul_sum, Finset.mul_sum] at h
    calc
      _ = ∑ k ∈ Icc s n, w * (f k * (1 + S x ^ 2 / C x ^ 2) ^ p k) := by
        refine sum_congr rfl fun k _ => ?_
        dsimp only [L, w]; rw [hcos, hfrac, div_pow, one_pow]; ring
      _ = ∑ k ∈ Icc m r, w * (g k * (S x ^ 2 / C x ^ 2) ^ q k) := h
      _ = _ := by
        refine sum_congr rfl fun k _ => ?_
        dsimp only [R, w]; rw [hcos, hsin, div_pow]; ring
  let left (k : ℕ) := f k * 2 ^ (2 * p k) * gammaBinom (a (p k)) (a (p k) / 2) *
    (gammaBinom (u - p k + v) (v / 2))⁻¹
  let right (k : ℕ) := g k * gammaBinom (a (q k)) (a (q k) / 2) *
    gammaBinom (b (q k)) (b (q k) / 2) * (gammaBinom (u + v) (b (q k) / 2))⁻¹
  have evalL (k) (hk : k ∈ Icc s n) : (∫ x in (0 : ℝ)..Real.pi, L k x) =
      c * gammaBinom v (v / 2) * left k := by
    dsimp only [L, C, S]
    rw [intervalIntegral.integral_const_mul,
      integral_cos_half_cpow_mul_sin_half_cpow _ _ (hp k hk) hv]
    have hscale : (2 : ℂ) ^ (-a (p k) - v) =
        (2 : ℂ) ^ (-2 * u - 2 * v) * 2 ^ (2 * p k) := by
      rw [← cpow_natCast, ← cpow_add _ _ ht]; congr 1; dsimp [a]; push_cast; ring
    rw [hscale, show (a (p k) + v) / 2 = u - p k + v by dsimp [a]; ring,
      shifted_complement (u - p k + v) (a (p k) / 2),
      show u - p k + v - a (p k) / 2 = v / 2 by dsimp [a]; ring]
    dsimp only [c, left]; ring
  have evalR (k) (hk : k ∈ Icc m r) : (∫ x in (0 : ℝ)..Real.pi, R k x) = c * right k := by
    dsimp only [R, C, S]
    rw [intervalIntegral.integral_const_mul, integral_cos_half_cpow_mul_sin_half_cpow _ _
      (hq k hk) (hshift _), show -a (q k) - b (q k) = -2 * u - 2 * v by dsimp [a,b]; ring,
      show (a (q k) + b (q k)) / 2 = u + v by dsimp [a,b]; ring,
      shifted_complement (u + v) (a (q k) / 2),
      show u + v - a (q k) / 2 = b (q k) / 2 by dsimp [a,b]; ring]
    dsimp only [c, right]; ring
  have hI := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) Real.pi_pos.le hpt
  rw [intervalIntegral.integral_finsetSum hL, intervalIntegral.integral_finsetSum hR,
    sum_congr rfl evalL, sum_congr rfl evalR, ← mul_sum, ← mul_sum, mul_assoc] at hI
  have h := mul_left_cancel₀ hc hI
  change (∑ k ∈ Icc s n, left k) = (gammaBinom v (v / 2))⁻¹ * ∑ k ∈ Icc m r, right k
  rw [← h, inv_mul_cancel_left₀ (central_factor_ne_zero v hv)]

end MetaMathlibExt
