/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Bounds for the dominant root of the `k`-Pell–Lucas polynomial

We bound the positive root `α` of the `k`-Pell–Lucas characteristic polynomial
`Φ_k(x) = x^k - 2x^{k-1} - x^{k-2} - ⋯ - x - 1` and the Binet coefficient
`g_k(z) = (z - 1) / ((k + 1) z^2 - 3kz + k - 1)` at `α` and at the other complex roots.

## Main results

* `MetaMathlibExt.kPellLucas_dominantRoot_bounds`: `0.276 < g_k(α) < 0.5`,
  `|g_k(β)| < 1` for every complex root `β ≠ α` of `Φ_k`, and
  `φ^2 (1 - φ^{-k}) < α < φ^2` where `φ` is the golden ratio.

## References

* Mohamadou Bachabi, Bakary Kourouma, and Alain Togbé, *On k-Pell-Lucas Numbers Close to a
  Power of 2*, INTEGERS 25 (2025), Article A67, Lemma 1.
-/

namespace MetaMathlibExt

open Real

private theorem natCast_add_one_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
  exact_mod_cast Nat.lt_two_pow_self (n := n)

/-- For `x` in a commutative ring and `n ≥ 1`, the product `(x - 1) Φ_n(x)` telescopes to
`x ^ (n + 1) - 3 x ^ n + x ^ (n - 1) + 1`. -/
private theorem sub_one_mul_kPellLucas_poly {R : Type*} [CommRing R] (x : R) {n : ℕ}
    (hn : 1 ≤ n) :
    (x - 1) * (x ^ n - 2 * x ^ (n - 1) - ∑ i ∈ Finset.range (n - 1), x ^ i)
      = x ^ (n + 1) - 3 * x ^ n + x ^ (n - 1) + 1 := by
  linear_combination -geom_sum_mul x (n - 1) - 2 * mul_pow_sub_one (by omega : n ≠ 0) x

/-- For every complex number `β`, `‖β - 1‖ ≤ ‖β‖ + 1`. -/
private theorem norm_sub_one_le (β : ℂ) : ‖β - 1‖ ≤ ‖β‖ + 1 := by
  simpa only [norm_one] using norm_sub_le β 1

/-- For complex numbers `a`, `c`, `d` with `‖a * c‖ < ‖d * c‖`, the quotient `a / d` has norm
less than one. -/
private theorem norm_div_lt_one_of_mul {a c d : ℂ} (h : ‖a * c‖ < ‖d * c‖) : ‖a / d‖ < 1 := by
  rw [norm_mul, norm_mul] at h
  have h' := lt_of_mul_lt_mul_right h (norm_nonneg c)
  rw [norm_div]
  exact (div_lt_one ((norm_nonneg a).trans_lt h')).mpr h'

/-- For every complex number `β` and natural number `n`, the scaled denominator
`β ^ (n + 1) - β ^ (n - 1) - n` has norm at least `n - (‖β‖ ^ (n + 1) + ‖β‖ ^ (n - 1))`. -/
private theorem natCast_sub_le_norm_denominator (β : ℂ) (n : ℕ) :
    (n : ℝ) - (‖β‖ ^ (n + 1) + ‖β‖ ^ (n - 1)) ≤ ‖β ^ (n + 1) - β ^ (n - 1) - n‖ := by
  have h := norm_sub_norm_le (n : ℂ) (β ^ (n + 1) - β ^ (n - 1))
  have h' := norm_sub_le (β ^ (n + 1)) (β ^ (n - 1))
  rw [RCLike.norm_natCast, norm_sub_rev (n : ℂ)] at h
  rw [norm_pow, norm_pow] at h'
  linarith only [h, h']

/-- For a natural number `n ≥ 4` and a complex number `β` with `‖β‖ ≤ 1` and `‖β - 1‖ < 2`, the
scaled numerator `(β - 1) β ^ (n - 1)` is smaller in norm than the scaled denominator
`β ^ (n + 1) - β ^ (n - 1) - n`. -/
private theorem norm_numerator_lt_norm_denominator {n : ℕ} (hn : 4 ≤ n) {β : ℂ}
    (hβ : ‖β‖ ≤ 1) (hβ1 : ‖β - 1‖ < 2) :
    ‖(β - 1) * β ^ (n - 1)‖ < ‖β ^ (n + 1) - β ^ (n - 1) - n‖ := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : ‖β‖ ^ (n - 1) ≤ 1 := pow_le_one₀ (norm_nonneg β) hβ
  have hq : ‖β‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg β) hβ
  rw [norm_mul, norm_pow]
  linarith only [mul_le_of_le_one_right (norm_nonneg (β - 1)) hp, hβ1, hn4, hp, hq,
    natCast_sub_le_norm_denominator β n]

/-- **Bounds for the dominant root of the $k$-Pell–Lucas polynomial (Lemma 1).** Let $k \ge 2$ be
a natural number and let $\alpha > 0$ be a real number with
$\alpha^k = 2\alpha^{k-1} + \sum_{i=0}^{k-2} \alpha^i$, that is, a positive real root of
$\Phi_k(x) = x^k - 2x^{k-1} - \sum_{i=0}^{k-2} x^i$. Write
$g_k(z) = (z - 1) / ((k + 1) z^2 - 3kz + k - 1)$ and let $\varphi$ be the golden ratio. Then
(a) $0.276 < g_k(\alpha) < 0.5$, and $|g_k(\beta)| < 1$ for every complex root $\beta \ne \alpha$
of $\Phi_k$; and (b) $\varphi^2 (1 - \varphi^{-k}) < \alpha < \varphi^2$.

Source: Mohamadou Bachabi, Bakary Kourouma, and Alain Togbé, *On k-Pell-Lucas Numbers Close to
a Power of 2*, INTEGERS 25 (2025), Article A67, Lemma 1 (`integers-2025-A67-lem-1`). -/
public theorem kPellLucas_dominantRoot_bounds (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (hα : 0 < α)
    (hroot : α ^ k = 2 * α ^ (k - 1) + ∑ i ∈ Finset.range (k - 1), α ^ i) :
    (0.276 < (α - 1) / ((k + 1) * α ^ 2 - 3 * k * α + k - 1) ∧
      (α - 1) / ((k + 1) * α ^ 2 - 3 * k * α + k - 1) < 0.5 ∧
      ∀ β : ℂ, β ^ k = 2 * β ^ (k - 1) + ∑ i ∈ Finset.range (k - 1), β ^ i → β ≠ α →
        ‖(β - 1) / ((k + 1) * β ^ 2 - 3 * k * β + k - 1)‖ < 1) ∧
    goldenRatio ^ 2 * (1 - (goldenRatio ^ k)⁻¹) < α ∧ α < goldenRatio ^ 2 := by
  have hk1 : 1 ≤ k := by omega
  have hpow : α ^ k = α ^ (k - 1) * α := (pow_sub_one_mul (by omega) α).symm
  have hroot' := hroot
  rw [hpow] at hroot'
  have hsum : (α - 2) * α ^ (k - 1) = ∑ i ∈ Finset.range (k - 1), α ^ i := by
    linarith [hroot']
  have hpos : 0 < (α - 2) * α ^ (k - 1) := by
    rw [hsum]
    exact Finset.sum_pos (fun _ _ ↦ pow_pos hα _) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hα₂ : 2 < α := sub_pos.mp (pos_of_mul_pos_left hpos (by positivity))
  have hE : 0 < 1 / α ^ (k - 1) := one_div_pos.mpr (pow_pos hα _)
  have hres : α ^ 2 - 3 * α + 1 = -(1 / α ^ (k - 1)) := by
    rw [← neg_div, eq_div_iff (pow_ne_zero _ hα.ne')]
    linear_combination (α - 1) * hroot + (3 - α) * hpow - sub_one_mul_kPellLucas_poly α hk1
  have hkle : (k : ℝ) ≤ 2 ^ (k - 1) := by
    have h := natCast_add_one_le_two_pow (k - 1)
    rw [Nat.cast_sub hk1, Nat.cast_one] at h
    linarith [h]
  have hαpow : (2 : ℝ) ^ (k - 1) < α ^ (k - 1) :=
    pow_lt_pow_left₀ hα₂ (by norm_num) (by omega)
  have hkE : (k : ℝ) * (1 / α ^ (k - 1)) < 1 := by
    rw [mul_one_div, div_lt_one (pow_pos hα _)]
    exact lt_of_le_of_lt hkle hαpow
  have hD_eq : (k + 1) * α ^ 2 - 3 * k * α + k - 1
      = α ^ 2 - 1 - (k : ℝ) * (1 / α ^ (k - 1)) := by
    linear_combination (k : ℝ) * hres
  have hαsq : (4 : ℝ) < α ^ 2 := by nlinarith [hα₂]
  have hD : 0 < (k + 1) * α ^ 2 - 3 * k * α + k - 1 := by
    rw [hD_eq]
    linarith [hkE, hαsq]
  have hprod : (goldenRatio + 1 - α) * (α + goldenRatio - 2) = 1 / α ^ (k - 1) := by
    linear_combination goldenRatio_sq - hres
  have hfactor : (1 : ℝ) ≤ α + goldenRatio - 2 := by
    linarith [hα₂, one_lt_goldenRatio]
  have hδpos : 0 < goldenRatio + 1 - α :=
    pos_of_mul_pos_left (hprod ▸ hE) (by linarith [hfactor])
  have hδle : goldenRatio + 1 - α ≤ 1 / α ^ (k - 1) := by
    have h := mul_le_mul_of_nonneg_left hfactor hδpos.le
    rw [mul_one, hprod] at h
    exact h
  have hub : α < goldenRatio ^ 2 := by
    calc α < goldenRatio + 1 := by linarith [hδpos]
      _ = goldenRatio ^ 2 := goldenRatio_sq.symm
  have hφα : goldenRatio < α := lt_trans goldenRatio_lt_two hα₂
  have hpow_le : goldenRatio ^ (k - 2) ≤ goldenRatio ^ (k - 1) :=
    pow_le_pow_right₀ one_lt_goldenRatio.le (by omega)
  have hpow_lt : goldenRatio ^ (k - 1) < α ^ (k - 1) :=
    pow_lt_pow_left₀ hφα goldenRatio_pos.le (by omega)
  have hφk : goldenRatio ^ k = goldenRatio ^ (k - 2) * goldenRatio ^ 2 := by
    conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add]
  have hE_lt : 1 / α ^ (k - 1) < goldenRatio ^ 2 * (goldenRatio ^ k)⁻¹ := by
    have hpos : 0 < goldenRatio ^ (k - 2) := pow_pos goldenRatio_pos _
    have hlt : goldenRatio ^ (k - 2) < α ^ (k - 1) := lt_of_le_of_lt hpow_le hpow_lt
    have h1 : goldenRatio ^ (k - 2) ≠ 0 := pow_ne_zero _ goldenRatio_ne_zero
    have h2 : (goldenRatio : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ goldenRatio_ne_zero
    have hQ : goldenRatio ^ 2 * (goldenRatio ^ k)⁻¹ = 1 / goldenRatio ^ (k - 2) := by
      rw [hφk]
      field_simp
    rw [hQ]
    exact one_div_lt_one_div_of_lt hpos hlt
  have hlb : goldenRatio ^ 2 * (1 - (goldenRatio ^ k)⁻¹) < α := by
    have hδ : goldenRatio ^ 2 - α ≤ 1 / α ^ (k - 1) := by
      rw [goldenRatio_sq]
      exact hδle
    rw [mul_sub, mul_one]
    linarith [hδ, hE_lt]
  have hsq1 : (1 : ℝ) < (α - 1) ^ 2 := by
    nlinarith [mul_pos hα (sub_pos.mpr hα₂)]
  have hg_hi : (α - 1) / ((k + 1) * α ^ 2 - 3 * k * α + k - 1) < 0.5 := by
    rw [div_lt_iff₀ hD, hD_eq]
    linarith [hkE, hsq1]
  have hsqrt : Real.sqrt 5 < 155 / 69 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hφ : (0.276 : ℝ) * (α + 1) < 1 := by
    have h1 : (0.276 : ℝ) * (α + 1) < 0.276 * (goldenRatio ^ 2 + 1) :=
      mul_lt_mul_of_pos_left (by linarith [hub]) (by norm_num)
    have hφdef : goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
    have hφ2 : goldenRatio ^ 2 + 1 = (5 + Real.sqrt 5) / 2 := by
      rw [goldenRatio_sq, hφdef]
      ring
    rw [hφ2] at h1
    have hs : (0.276 : ℝ) * Real.sqrt 5 < 0.276 * (155 / 69) :=
      mul_lt_mul_of_pos_left hsqrt (by norm_num)
    have e : (0.276 : ℝ) * (155 / 69) = 0.62 := by norm_num
    rw [e] at hs
    have h2 : (0.276 : ℝ) * ((5 + Real.sqrt 5) / 2) < 1 := by linarith [hs]
    linarith [h1, h2]
  have hg_lo : (0.276 : ℝ) < (α - 1) / ((k + 1) * α ^ 2 - 3 * k * α + k - 1) := by
    rw [lt_div_iff₀ hD, hD_eq]
    have hkE0 : 0 < (k : ℝ) * (1 / α ^ (k - 1)) :=
      mul_pos (by exact_mod_cast (by omega : 0 < k)) hE
    have hα1 : (0 : ℝ) < α - 1 := by linarith [hα₂]
    calc (0.276 : ℝ) * (α ^ 2 - 1 - (k : ℝ) * (1 / α ^ (k - 1)))
        = 0.276 * ((α - 1) * (α + 1)) - 0.276 * ((k : ℝ) * (1 / α ^ (k - 1))) := by ring
      _ < 0.276 * ((α - 1) * (α + 1)) := by
          have h := mul_pos (show (0 : ℝ) < 0.276 by norm_num) hkE0
          linarith [h]
      _ = (0.276 * (α + 1)) * (α - 1) := by ring
      _ ≤ 1 * (α - 1) := mul_le_mul_of_nonneg_right hφ.le hα1.le
      _ = α - 1 := one_mul _
  refine ⟨⟨hg_lo, hg_hi, ?_⟩, hlb, hub⟩
  intro β hβ
  have h2 : β * β ^ (k - 1) = β ^ k := mul_pow_sub_one (by omega) β
  have hf : β ^ (k + 1) - 3 * β ^ k + β ^ (k - 1) + 1 = 0 := by
    linear_combination (β - 1) * hβ - sub_one_mul_kPellLucas_poly β hk1
  have ea : β ^ 2 * β ^ (k - 1) = β ^ (k + 1) := by
    rw [pow_two, mul_assoc, h2, ← pow_succ']
  have hident1 : ((k + 1) * β ^ 2 - 3 * k * β + k - 1) * β ^ (k - 1)
      = β ^ (k + 1) - β ^ (k - 1) - k := by
    linear_combination (k : ℂ) * hf + ((k : ℂ) + 1) * ea - (3 * (k : ℂ)) * h2
  have hident2 : ((k + 1) * β ^ 2 - 3 * k * β + k - 1) * β ^ (k - 1)
      = (3 * β - 2) * β ^ (k - 1) - (k + 1) := by
    linear_combination ((k : ℂ) + 1) * hf + ((k : ℂ) + 1) * ea - (3 * (k : ℂ) + 3) * h2
  rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | h4
  · -- k = 2: the denominator equals 4 on every root.
    intro _
    have e21 : (2 : ℕ) - 1 = 1 := rfl
    simp only [e21, Finset.sum_range_one, pow_one, pow_zero] at hβ
    have hden2 : (3 : ℂ) * β ^ 2 - 6 * β + 1 = 4 := by linear_combination 3 * hβ
    have hD2 : (((2 : ℕ) : ℂ) + 1) * β ^ 2 - 3 * (((2 : ℕ)) : ℂ) * β + (((2 : ℕ)) : ℂ) - 1
        = 3 * β ^ 2 - 6 * β + 1 := by
      simp only [Nat.cast_ofNat]
      ring
    have hr2 : ‖β‖ ^ 2 ≤ 2 * ‖β‖ + 1 := by
      calc ‖β‖ ^ 2 = ‖β ^ 2‖ := (norm_pow β 2).symm
        _ = ‖(2 : ℂ) * β + 1‖ := by rw [hβ]
        _ ≤ 2 * ‖β‖ + 1 := by
            have n2 : ‖(2 : ℂ)‖ = 2 := RCLike.norm_natCast 2
            calc ‖(2 : ℂ) * β + 1‖ ≤ ‖(2 : ℂ) * β‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
              _ = 2 * ‖β‖ + 1 := by rw [norm_mul, norm_one, n2]
    have hr3 : ‖β‖ < 3 := by
      by_contra hcon
      push Not at hcon
      have h9 := mul_nonneg (sub_nonneg.mpr hcon) (show (0 : ℝ) ≤ ‖β‖ + 1 by positivity)
      linarith [hr2, h9]
    have hsub4 : ‖β - 1‖ < 4 := by linarith only [norm_sub_one_le β, hr3]
    have n4 : ‖(4 : ℂ)‖ = 4 := by simp
    rw [hD2, hden2, norm_div, n4, div_lt_one (by norm_num)]
    exact hsub4
  · -- k = 3: factor off the dominant root.
    intro hne
    have e31 : (3 : ℕ) - 1 = 2 := rfl
    rw [e31, geom_sum_two] at hβ hroot
    have hroot3c : ((α : ℂ)) ^ 3 = 2 * (α : ℂ) ^ 2 + ((α : ℂ) + 1) := by
      exact_mod_cast hroot
    have hfac : (β - α) * (β ^ 2 + (α - 2) * β + (α ^ 2 - 2 * α - 1)) = 0 := by
      linear_combination hβ - hroot3c
    have hquad : β ^ 2 + ((α : ℂ) - 2) * β + (((α : ℂ) ^ 2 - 2 * (α : ℂ) - 1)) = 0 := by
      rcases mul_eq_zero.mp hfac with h | h
      · exact absurd (sub_eq_zero.mp h) hne
      · exact h
    have hΦ244 : (2.44 : ℝ) ^ 3 - 2 * (2.44 : ℝ) ^ 2 - 2.44 - 1 < 0 := by norm_num
    have hα244 : (2.44 : ℝ) < α := by
      by_contra hcon
      push Not at hcon
      have hdiff : (α ^ 3 - 2 * α ^ 2 - α - 1) - ((2.44 : ℝ) ^ 3 - 2 * (2.44 : ℝ) ^ 2 - 2.44 - 1)
          = (α - 2.44) * (α ^ 2 + 2.44 * α + (2.44 : ℝ) ^ 2 - 2 * (α + 2.44) - 1) := by ring
      have hQ : (0 : ℝ) < α ^ 2 + 2.44 * α + (2.44 : ℝ) ^ 2 - 2 * (α + 2.44) - 1 := by
        linarith [hαsq, hα₂]
      have hle := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcon) hQ.le
      rw [← hdiff] at hle
      have hΦα : α ^ 3 - 2 * α ^ 2 - α - 1 = 0 := by linarith [hroot]
      rw [hΦα] at hle
      linarith [hΦ244]
    have hD : (α - 2) ^ 2 - 4 * (α ^ 2 - 2 * α - 1) < 0 := by
      have h1 : (0 : ℝ) < (α - 2.44) * (3 * α + 3.32) :=
        mul_pos (by linarith [hα244]) (by linarith [hα₂])
      linarith [h1]
    have him_eq : β.im * (2 * β.re + α - 2) = 0 := by
      have h := congrArg Complex.im hquad
      simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.sub_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.one_im, Complex.zero_im, mul_zero, zero_mul, add_zero, sub_zero] at h
      linear_combination h
    have hre : β.re ^ 2 - β.im ^ 2 + (α - 2) * β.re + (α ^ 2 - 2 * α - 1) = 0 := by
      have h := congrArg Complex.re hquad
      simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re,
        Complex.zero_re, mul_zero, zero_mul, sub_zero] at h
      linear_combination h
    by_cases him0 : β.im = 0
    · -- Real β would need a nonnegative discriminant.
      have hqr : β.re ^ 2 + (α - 2) * β.re + (α ^ 2 - 2 * α - 1) = 0 := by
        rw [him0] at hre
        norm_num at hre
        linear_combination hre
      have hsq : (β.re + (α - 2) / 2) ^ 2
          = ((α - 2) ^ 2 - 4 * (α ^ 2 - 2 * α - 1)) / 4 := by
        linear_combination hqr
      have hnn := sq_nonneg (β.re + (α - 2) / 2)
      rw [hsq] at hnn
      linarith [hD, hnn]
    · push Not at him0
      have him2 : 2 * β.re + α - 2 = 0 :=
        (mul_eq_zero.mp him_eq).resolve_left him0
      have hnorm : ‖β‖ ^ 2 = α ^ 2 - 2 * α - 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        linear_combination β.re * him2 - hre
      have hαinv : α * (α ^ 2 - 2 * α - 1) = 1 := by linear_combination hroot
      have hnorm2 : ‖β‖ ^ 2 = 1 / α := by
        rw [hnorm, eq_div_iff hα.ne']
        linarith [hαinv]
      have hr212 : ‖β‖ ^ 2 < 1 / 2 := by
        rw [hnorm2]
        exact one_div_lt_one_div_of_lt (by norm_num) hα₂
      have hr1 : ‖β‖ < 1 :=
        lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith only [hr212])
      have hr4 : ‖β‖ ^ 4 < 1 / 4 := by
        calc ‖β‖ ^ 4 = (‖β‖ ^ 2) ^ 2 := by rw [← pow_mul]
          _ < (1 / 2) ^ 2 := pow_lt_pow_left₀ hr212 (by positivity) (by norm_num)
          _ = 1 / 4 := by norm_num
      have hnum : ‖β - 1‖ * ‖β‖ ^ 2 ≤ 2 * ‖β‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [norm_sub_one_le β, hr1]) (sq_nonneg _)
      have hden := natCast_sub_le_norm_denominator β 3
      refine norm_div_lt_one_of_mul (c := β ^ (3 - 1)) ?_
      rw [hident1, norm_mul, norm_pow]
      norm_num only [Nat.cast_ofNat] at hden ⊢
      linarith only [hnum, hden, hr212, hr4]
  · -- k ≥ 4: split on the size of β.
    intro _
    have h4r : (4 : ℝ) ≤ k := by exact_mod_cast h4
    have h3eq : 3 * β ^ k = β ^ (k + 1) + β ^ (k - 1) + 1 := by
      linear_combination -hf
    rcases lt_trichotomy ‖β‖ 1 with hr | hr | hr
    · -- |β| < 1: the first identity form gives |g| < 2 / 2.
      refine norm_div_lt_one_of_mul (c := β ^ (k - 1)) ?_
      rw [hident1]
      exact norm_numerator_lt_norm_denominator h4 hr.le
        (by linarith only [norm_sub_one_le β, hr])
    · -- |β| = 1: β = -1 is impossible, and otherwise |β - 1| < 2.
      have hr1 : ‖β‖ = 1 := hr
      have hβm1 : β ≠ -1 := by
        rintro rfl
        have m1sq : ((-1 : ℂ) ^ 2) = 1 := by rw [pow_two]; ring
        have ea : (-1 : ℂ) ^ (k + 1) = (-1 : ℂ) ^ (k - 1) := by
          rw [show k + 1 = (k - 1) + 2 by omega, pow_add, m1sq, mul_one]
        have eb : (-1 : ℂ) ^ k = -(-1 : ℂ) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
        rw [ea, eb] at hf
        have h5 : 5 * (-1 : ℂ) ^ (k - 1) + 1 = 0 := by linear_combination hf
        have hs2 : ((-1 : ℂ) ^ (k - 1)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm (k - 1) 2, pow_mul, m1sq, one_pow]
        have h5' : 5 * (-1 : ℂ) ^ (k - 1) = -1 := by linear_combination h5
        have hcon2 := congrArg (· ^ 2) h5'
        simp only [mul_pow] at hcon2
        rw [hs2] at hcon2
        norm_num at hcon2
      have hr2 : β.re * β.re + β.im * β.im = 1 := by
        have e : ‖β‖ ^ 2 = β.re * β.re + β.im * β.im := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        rw [hr1] at e
        norm_num at e
        exact e.symm
      have hsub2 : ‖β - 1‖ < 2 := by
        have hsq : ‖β - 1‖ ^ 2 = 2 - 2 * β.re := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
          linear_combination hr2
        by_contra hcon
        push Not at hcon
        have h4 : (4 : ℝ) ≤ ‖β - 1‖ ^ 2 := by
          have h := mul_nonneg (sub_nonneg.mpr hcon) (show (0 : ℝ) ≤ ‖β - 1‖ + 2 by positivity)
          linarith only [h]
        have hre1 : β.re ≤ -1 := by linarith only [h4, hsq]
        have hre2 : (1 : ℝ) ≤ β.re * β.re := by
          have h := mul_nonneg (show (0 : ℝ) ≤ -1 - β.re by linarith only [hre1])
            (show (0 : ℝ) ≤ -1 - β.re by linarith only [hre1])
          linarith only [h, hre1]
        have him0 : β.im = 0 := by
          have h0 : β.im * β.im = 0 := by linarith only [hr2, hre2, mul_self_nonneg β.im]
          rcases mul_eq_zero.mp h0 with h | h <;> exact h
        have hr2' : β.re * β.re = 1 := by
          rw [him0] at hr2
          simpa using hr2
        have hre3 : β.re = -1 := by
          have h := mul_self_nonneg (β.re + 1)
          linarith only [hr2', hre1, h]
        apply hβm1
        rw [Complex.ext_iff]
        constructor <;> simp [hre3, him0]
      refine norm_div_lt_one_of_mul (c := β ^ (k - 1)) ?_
      rw [hident1]
      exact norm_numerator_lt_norm_denominator h4 hr1.le hsub2
    · -- 1 < |β|: split at 2.
      by_cases hr2 : ‖β‖ < 2
      · -- 1 < r < 2 is impossible since f(r) < 0 there.
        have htri : 3 * ‖β‖ ^ k ≤ ‖β‖ ^ (k + 1) + ‖β‖ ^ (k - 1) + 1 := by
          have n3 : ‖(3 : ℂ)‖ = 3 := by norm_num
          calc 3 * ‖β‖ ^ k = ‖3 * β ^ k‖ := by rw [norm_mul, norm_pow, n3]
            _ = ‖β ^ (k + 1) + β ^ (k - 1) + 1‖ := by rw [h3eq]
            _ ≤ ‖β ^ (k + 1)‖ + ‖β ^ (k - 1)‖ + ‖(1 : ℂ)‖ := norm_add₃_le
            _ = ‖β‖ ^ (k + 1) + ‖β‖ ^ (k - 1) + 1 := by simp only [norm_pow, norm_one]
        have hrr : (0 : ℝ) < ‖β‖ := lt_trans (by norm_num) hr
        have hmul_neg : ‖β‖ ^ (k - 1) * (‖β‖ - 2) < 0 :=
          mul_neg_of_pos_of_neg (pow_pos hrr _) (by linarith only [hr2])
        have hsum_ge : (1 : ℝ) ≤ ∑ i ∈ Finset.range (k - 1), ‖β‖ ^ i := by
          have h := Finset.single_le_sum (f := fun i : ℕ => ‖β‖ ^ i)
            (fun i _ => pow_nonneg hrr.le i) (Finset.mem_range.mpr (by omega : 0 < k - 1))
          simpa using h
        have hrk : ‖β‖ * ‖β‖ ^ (k - 1) = ‖β‖ ^ k := mul_pow_sub_one (by omega) ‖β‖
        have hΦ : ‖β‖ ^ k - 2 * ‖β‖ ^ (k - 1) - ∑ i ∈ Finset.range (k - 1), ‖β‖ ^ i < 0 := by
          have e : ‖β‖ ^ k - 2 * ‖β‖ ^ (k - 1) = ‖β‖ ^ (k - 1) * (‖β‖ - 2) := by
            rw [← hrk]
            ring
          rw [e]
          linarith only [hmul_neg, hsum_ge]
        have hneg : ‖β‖ ^ (k + 1) - 3 * ‖β‖ ^ k + ‖β‖ ^ (k - 1) + 1 < 0 := by
          rw [← sub_one_mul_kPellLucas_poly ‖β‖ hk1]
          exact mul_neg_of_pos_of_neg (sub_pos.mpr hr) hΦ
        linarith only [htri, hneg]
      · -- 2 ≤ r: the second identity form gives |g| < 1.
        push Not at hr2
        have h2k : (k : ℝ) + 1 < 2 ^ (k - 1) := by
          have h10 : (k : ℝ) - 1 ≤ 2 ^ (k - 2) := by
            have h := natCast_add_one_le_two_pow (k - 2)
            have hk2 : 2 ≤ k := by omega
            rw [Nat.cast_sub hk2] at h
            norm_num at h
            linarith only [h]
          have e : (2 : ℝ) ^ (k - 1) = 2 * 2 ^ (k - 2) := by
            conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
          rw [e]
          linarith only [h10, h4r]
        have hnum_le : ‖(β - 1) * β ^ (k - 1)‖ ≤ (‖β‖ + 1) * ‖β‖ ^ (k - 1) := by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right (norm_sub_one_le β) (pow_nonneg (norm_nonneg β) _)
        have h3β : (3 : ℝ) * ‖β‖ - 2 ≤ ‖3 * β - 2‖ := by
          simpa using norm_sub_norm_le (3 * β) 2
        have hden_ge : (3 * ‖β‖ - 2) * ‖β‖ ^ (k - 1) - ((k : ℝ) + 1)
            ≤ ‖(3 * β - 2) * β ^ (k - 1) - (k + 1)‖ := by
          have hsub := norm_sub_norm_le ((3 * β - 2) * β ^ (k - 1)) ((k : ℂ) + 1)
          have hkn := norm_add_le (k : ℂ) 1
          rw [RCLike.norm_natCast, norm_one] at hkn
          rw [norm_mul, norm_pow] at hsub
          linarith only [hsub, hkn,
            mul_le_mul_of_nonneg_right h3β (pow_nonneg (norm_nonneg β) (k - 1))]
        have hkey : (k : ℝ) + 1 < ‖β‖ ^ (k - 1) * (2 * ‖β‖ - 3) := by
          have hpowge : (2 : ℝ) ^ (k - 1) ≤ ‖β‖ ^ (k - 1) :=
            pow_le_pow_left₀ (by norm_num) hr2 _
          calc (k : ℝ) + 1 < 2 ^ (k - 1) := h2k
            _ = 2 ^ (k - 1) * 1 := (mul_one _).symm
            _ ≤ ‖β‖ ^ (k - 1) * (2 * ‖β‖ - 3) :=
                mul_le_mul hpowge (by linarith only [hr2]) (by positivity) (by positivity)
        refine norm_div_lt_one_of_mul (c := β ^ (k - 1)) ?_
        rw [hident2]
        linarith only [hnum_le, hden_ge, hkey]

end MetaMathlibExt
