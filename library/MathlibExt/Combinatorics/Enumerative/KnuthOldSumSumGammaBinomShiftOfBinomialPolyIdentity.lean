/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.HalfAngleBetaIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Shifted central binomial transform of a polynomial identity

The theorem `MetaMathlibExt.sum_gammaBinom_shift_of_binomial_poly_identity'` proves the
dual shifted transform by substituting the negative reciprocal of the squared half-angle
cosine in a polynomial identity and integrating the resulting mixed half-angle powers.
The real-part hypotheses ensure integrability of every summand.

## Main results

* `MetaMathlibExt.sum_gammaBinom_shift_of_binomial_poly_identity'`

## References

Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and
Related Sums*, INTEGERS 26 (2026), Article A19 (preprint arXiv:2412.00040, whose
Theorems 1-26 carry the same statements under a different numbering).
-/

namespace MetaMathlibExt

@[expose] public section

open Complex Finset MeasureTheory

/-- **Shifted central binomial transform of a polynomial identity, dual form.** Let
$s, n, m, r$ be natural numbers, $f, g : \mathbb{N} \to \mathbb{C}$ and
$p, q : \mathbb{N} \to \mathbb{N}$ such that
$\sum_{k=s}^{n} f(k) (1+t)^{p(k)} = \sum_{k=m}^{r} g(k) t^{q(k)}$ for every complex $t$, and
let $u, v$ be complex numbers with $\operatorname{Re} v > -1$,
$\operatorname{Re}(2(u-p(j))+v) > -1$ for $s \le j \le n$ and
$\operatorname{Re}(2(u-q(j))+v) > -1$ for $m \le j \le r$. Then

$$
\sum_{k=m}^{r} (-1)^{q(k)} g(k)\, 2^{2q(k)} \binom{2(u-q(k))+v}{(2(u-q(k))+v)/2}
\binom{u-q(k)+v}{v/2}^{-1}
= \binom{v}{v/2}^{-1} \sum_{k=s}^{n} (-1)^{p(k)} f(k) \binom{2(u-p(k))+v}{(2(u-p(k))+v)/2}
\binom{2p(k)+v}{(2p(k)+v)/2} \binom{u+v}{(2p(k)+v)/2}^{-1},
$$

where $\binom{a}{b} = \Gamma(a+1)/(\Gamma(b+1)\Gamma(a-b+1))$ is the generalized binomial
coefficient of complex numbers $a, b$.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Theorem 8 (`integers-2026-A19-thm-8`). -/
public theorem sum_gammaBinom_shift_of_binomial_poly_identity' (s n m r : ℕ)
    (f g : ℕ → ℂ) (p q : ℕ → ℕ)
    (hP : ∀ t : ℂ, ∑ k ∈ Icc s n, f k * (1 + t) ^ p k = ∑ k ∈ Icc m r, g k * t ^ q k)
    (u v : ℂ) (hv : -1 < v.re) (hp : ∀ j ∈ Icc s n, -1 < (2 * (u - p j) + v).re)
    (hq : ∀ j ∈ Icc m r, -1 < (2 * (u - q j) + v).re) :
    ∑ k ∈ Icc m r,
        (-1) ^ q k * g k * 2 ^ (2 * q k) *
          gammaBinom (2 * (u - q k) + v) ((2 * (u - q k) + v) / 2) *
          (gammaBinom (u - q k + v) (v / 2))⁻¹ =
      (gammaBinom v (v / 2))⁻¹ *
        ∑ k ∈ Icc s n,
          (-1) ^ p k * f k * gammaBinom (2 * (u - p k) + v) ((2 * (u - p k) + v) / 2) *
            gammaBinom (2 * p k + v) ((2 * p k + v) / 2) *
            (gammaBinom (u + v) ((2 * p k + v) / 2))⁻¹
    := by
  let C (x : ℝ) : ℂ := Real.cos (x / 2)
  let S (x : ℝ) : ℂ := Real.sin (x / 2)
  let L (k : ℕ) (x : ℝ) :=
    (-1 : ℂ) ^ p k * f k * (C x ^ (2 * (u - p k) + v) * S x ^ (2 * p k + v))
  let R (k : ℕ) (x : ℝ) :=
    (-1 : ℂ) ^ q k * g k * (C x ^ (2 * (u - q k) + v) * S x ^ v)
  let c : ℂ := (2 : ℂ) ^ (-2 * u - 2 * v) * Real.pi
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  have hc : c ≠ 0 := mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl htwo))
    (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hshift (j : ℕ) : -1 < (2 * (j : ℂ) + v).re := by
    norm_num [add_re, mul_re]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hL (k : ℕ) (hk : k ∈ Icc s n) : IntervalIntegrable (L k) volume 0 Real.pi :=
    (intervalIntegrable_cos_half_cpow_mul_sin_half_cpow _ _ (hp k hk)
      (hshift (p k))).const_mul _
  have hR (k : ℕ) (hk : k ∈ Icc m r) : IntervalIntegrable (R k) volume 0 Real.pi :=
    (intervalIntegrable_cos_half_cpow_mul_sin_half_cpow _ _ (hq k hk) hv).const_mul _
  have hpoint : Set.EqOn (fun x => ∑ k ∈ Icc s n, L k x) (fun x => ∑ k ∈ Icc m r, R k x)
      (Set.Ioo 0 Real.pi) := by
    intro x hx
    have hx₀ := hx.1
    have hxπ := hx.2
    have hC : C x ≠ 0 := ofReal_ne_zero.mpr
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
    have hS : S x ≠ 0 := ofReal_ne_zero.mpr
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
    have hsq : C x ^ 2 + S x ^ 2 = 1 := by
      dsimp only [C, S]
      exact_mod_cast Real.cos_sq_add_sin_sq (x / 2)
    have hbase : 1 + -(C x ^ 2)⁻¹ = -(S x ^ 2) / C x ^ 2 := by
      field_simp
      linear_combination hsq
    let weight := C x ^ (2 * u + v) * S x ^ v
    have h := congrArg (fun y : ℂ => weight * y) (hP (-(C x ^ 2)⁻¹))
    change weight * (∑ k ∈ Icc s n, _) = weight * (∑ k ∈ Icc m r, _) at h
    rw [Finset.mul_sum, Finset.mul_sum] at h
    have hcancel (j : ℕ) :
        C x ^ (2 * (u - j) + v) = C x ^ (2 * u + v) / C x ^ (2 * j : ℕ) := by
      rw [show 2 * (u - (j : ℂ)) + v = 2 * u + v - ((2 * j : ℕ) : ℂ) by
        push_cast; ring, cpow_sub _ _ hC, cpow_natCast]
    calc
      (∑ k ∈ Icc s n, L k x) =
          ∑ k ∈ Icc s n, weight * (f k * (1 + -(C x ^ 2)⁻¹) ^ p k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [L, weight]
        rw [hcancel, cpow_add _ _ hS,
          show 2 * (p k : ℂ) = ((2 * p k : ℕ) : ℂ) by push_cast; rfl,
          cpow_natCast, hbase, div_pow,
          show -(S x ^ (2 : ℕ)) = (-1 : ℂ) * S x ^ 2 by ring, mul_pow]
        simp only [← pow_mul]
        ring
      _ = ∑ k ∈ Icc m r, weight * (g k * (-(C x ^ 2)⁻¹) ^ q k) := h
      _ = ∑ k ∈ Icc m r, R k x := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [R, weight]
        rw [hcancel, show -(C x ^ (2 : ℕ))⁻¹ = (-1 : ℂ) * (C x ^ 2)⁻¹ by ring,
          mul_pow, inv_pow, ← pow_mul]
        ring
  have hLeval (k : ℕ) (hk : k ∈ Icc s n) :
      (∫ x in (0 : ℝ)..Real.pi, L k x) = c *
        ((-1) ^ p k * f k *
          gammaBinom (2 * (u - p k) + v) ((2 * (u - p k) + v) / 2) *
          gammaBinom (2 * p k + v) ((2 * p k + v) / 2) *
          (gammaBinom (u + v) ((2 * p k + v) / 2))⁻¹) := by
    dsimp only [L, C, S]
    rw [intervalIntegral.integral_const_mul,
      integral_cos_half_cpow_mul_sin_half_cpow _ _ (hp k hk) (hshift (p k)),
      show -(2 * (u - (p k : ℂ)) + v) - (2 * p k + v) = -2 * u - 2 * v by ring,
      show (2 * (u - (p k : ℂ)) + v + (2 * p k + v)) / 2 = u + v by ring]
    have he : gammaBinom (u + v) ((2 * (u - p k) + v) / 2) =
        gammaBinom (u + v) ((2 * p k + v) / 2) := by
      simp only [gammaBinom]
      rw [show u + v - (2 * (u - (p k : ℂ)) + v) / 2 + 1 =
        (2 * p k + v) / 2 + 1 by ring,
        show u + v - (2 * (p k : ℂ) + v) / 2 + 1 =
          (2 * (u - p k) + v) / 2 + 1 by ring, mul_comm]
    rw [he]
    dsimp only [c]
    ring
  have hReval (k : ℕ) (hk : k ∈ Icc m r) :
      (∫ x in (0 : ℝ)..Real.pi, R k x) = c * gammaBinom v (v / 2) *
        ((-1) ^ q k * g k * 2 ^ (2 * q k) *
          gammaBinom (2 * (u - q k) + v) ((2 * (u - q k) + v) / 2) *
          (gammaBinom (u - q k + v) (v / 2))⁻¹) := by
    dsimp only [R, C, S]
    rw [intervalIntegral.integral_const_mul,
      integral_cos_half_cpow_mul_sin_half_cpow _ _ (hq k hk) hv,
      show -(2 * (u - (q k : ℂ)) + v) - v =
        (-2 * u - 2 * v) + ((2 * q k : ℕ) : ℂ) by push_cast; ring,
      cpow_add _ _ htwo, cpow_natCast,
      show (2 * (u - (q k : ℂ)) + v + v) / 2 = u - q k + v by ring]
    have he : gammaBinom (u - q k + v) ((2 * (u - q k) + v) / 2) =
        gammaBinom (u - q k + v) (v / 2) := by
      simp only [gammaBinom]
      rw [show u - (q k : ℂ) + v - (2 * (u - q k) + v) / 2 + 1 = v / 2 + 1 by ring,
        show u - (q k : ℂ) + v - v / 2 + 1 =
          (2 * (u - q k) + v) / 2 + 1 by ring, mul_comm]
    rw [he]
    dsimp only [c]
    ring
  have hI := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) Real.pi_pos.le hpoint
  rw [intervalIntegral.integral_finsetSum hL, intervalIntegral.integral_finsetSum hR] at hI
  have hI' :
      (∑ k ∈ Icc s n,
        (-1) ^ p k * f k *
          gammaBinom (2 * (u - p k) + v) ((2 * (u - p k) + v) / 2) *
          gammaBinom (2 * p k + v) ((2 * p k + v) / 2) *
          (gammaBinom (u + v) ((2 * p k + v) / 2))⁻¹) =
        gammaBinom v (v / 2) *
          (∑ k ∈ Icc m r,
            (-1) ^ q k * g k * 2 ^ (2 * q k) *
              gammaBinom (2 * (u - q k) + v) ((2 * (u - q k) + v) / 2) *
              (gammaBinom (u - q k + v) (v / 2))⁻¹) := by
    apply mul_left_cancel₀ hc
    rw [← mul_assoc]
    calc
      _ = ∑ k ∈ Icc s n, ∫ x in (0 : ℝ)..Real.pi, L k x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk => (hLeval k hk).symm
      _ = ∑ k ∈ Icc m r, ∫ x in (0 : ℝ)..Real.pi, R k x := hI
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk => hReval k hk
  have hvΓ : gammaBinom v (v / 2) ≠ 0 := by
    rw [gammaBinom, show v - v / 2 + 1 = v / 2 + 1 by ring]
    apply div_ne_zero
    · apply Gamma_ne_zero_of_re_pos
      rw [add_re, one_re]
      linarith
    · have hn : Gamma (v / 2 + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by
        rw [add_re, div_ofNat_re, one_re]
        linarith)
      exact mul_ne_zero hn hn
  rw [hI', ← mul_assoc, inv_mul_cancel₀ hvΓ, one_mul]

end

end MetaMathlibExt
