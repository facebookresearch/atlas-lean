/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.Analysis.Analytic.Order
public import MathlibExt.Analysis.Ramanujan.Part1Ch7Entry1Powersum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary estimates for the Riemann zeta function

Bounds for the tail of the first-order Euler–Maclaurin expansion of `ζ`, the identity for
`2 ^ z ζ(z)`, lower bounds for `ζ₁ = (s - 1) ζ` on the line `Re s = 2`, polynomial upper bounds
for `ζ₁` on `Re s ≥ -1`, the absence of zeros with `|Im s| ≤ 2` and real part at least `99 / 100`,
and the order of vanishing `zetaOrder` of `ζ`.
-/

@[expose] public section

namespace MetaMathlibExt

open Real MeasureTheory Metric Filter Topology
open MathlibExt.Analysis.Ramanujan.Part1Ch7.Entry1Powersum

/-- The periodic Bernoulli kernel of order three has norm at most `1 / 8`. -/
theorem norm_bernoulliKernel_three_le (x : ℝ) : ‖bernoulliKernel 3 x‖ ≤ 1 / 8 := by
  have h (t : ℝ) : bernoulliFun 3 t = t * (1 - t) * (1 / 2 - t) := by
    rw [bernoulliFun_eq_sum]
    norm_num [Finset.sum_range_succ, Nat.choose, bernoulli_two,
      bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide)]
    ring
  rw [bernoulliKernel_apply, h, Real.norm_eq_abs, abs_mul]
  have ht := Int.fract_nonneg x
  have hu := Int.fract_lt_one x
  rw [abs_of_nonneg (mul_nonneg ht (sub_nonneg.mpr hu.le))]
  have hh : |1 / 2 - Int.fract x| ≤ 1 / 2 := abs_le.mpr (by constructor <;> linarith)
  exact (mul_le_mul (show Int.fract x * (1 - Int.fract x) ≤ 1 / 4 by
    nlinarith [sq_nonneg (Int.fract x - 1 / 2)]) hh (abs_nonneg _) (by norm_num)).trans
    (by norm_num)

/-- A bound for the first-order Euler–Maclaurin tail of `ζ` at `z`, valid whenever
`-Re z - 3 ≤ r < -1`. -/
private theorem norm_powerSumTail_one_le {z : ℂ} {r : ℝ} (hz : -z.re - 3 ≤ r) (hr : r < -1) :
    ‖powerSumTail 1 (-z) 2‖ ≤ (-(2 : ℝ) ^ (r + 1) / (r + 1)) * (1 / 8) := by
  rw [powerSumTail_eq_integral]
  norm_num
  have hi := (integrableOn_Ioi_rpow_of_lt hr (by norm_num : (0 : ℝ) < 2)).mul_const
    (1 / 8 : ℝ)
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · refine (ae_restrict_mem measurableSet_Ioi).mono ?_
    intro x hx
    have h2 : 2 < x := hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.norm_real]
    refine mul_le_mul ?_ (norm_bernoulliKernel_three_le x) (norm_nonneg _) (by positivity)
    exact rpow_le_rpow_of_exponent_le (by linarith) (by simpa using hz)
  · rw [integral_mul_const, integral_Ioi_rpow_of_lt hr (by norm_num : (0 : ℝ) < 2)]

/-- For `Re z ≥ 0` the first-order Euler–Maclaurin tail of `ζ` at `z` has norm at most `1 / 64`. -/
private theorem norm_powerSumTail_one_le_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) :
    ‖powerSumTail 1 (-z) 2‖ ≤ 1 / 64 := by
  refine (norm_powerSumTail_one_le (z := z) (r := -3) (by linarith) (by norm_num)).trans ?_
  norm_num [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

/-- The Euler–Maclaurin expansion of `ζ(z)` with two correction terms, multiplied by `2 ^ z`,
valid for `z ≠ 1` and `Re z > -2`. -/
private theorem two_cpow_add_eq_two_cpow_mul_riemannZeta {z : ℂ} (h1 : z ≠ 1) (hr : -2 < z.re) :
    (2 : ℂ) ^ z + 1 / 2 + 2 / (z - 1) + z / 24 =
      (2 : ℂ) ^ z * riemannZeta z -
        (2 : ℂ) ^ z * powerSumRemainderFactor 1 (-z) * powerSumTail 1 (-z) 2 := by
  have h := chapter7PowerSum_exact_expansion (-z) 1 2 (by simpa using h1) one_pos
    (by simp; linarith) (by decide)
  rw [neg_neg, Finset.sum_range_one] at h
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hp : (2 : ℂ) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl h2)
  have hc : (2 : ℂ) ^ (-z - 2 + 1) = ((2 : ℂ) ^ z)⁻¹ * 2⁻¹ := by
    rw [show -z - 2 + 1 = -z + -1 by ring, Complex.cpow_add _ _ h2, Complex.cpow_neg,
      Complex.cpow_neg, Complex.cpow_one]
  have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  unfold chapter7PowerSum chapter7Entry1Term chapter7FallingGammaRatio chapter7NatCpow at h
  norm_num [hI, Finset.sum_pair, bernoulli_two, Nat.factorial, hc, Complex.cpow_add _ _ h2,
    Complex.cpow_neg] at h
  have hn : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  rw [show -z + 1 = -(z - 1) by ring] at h
  field_simp at h ⊢
  linear_combination 2 * h

/-- For `|Im z| ≤ 2`, the real part of `2 ^ z` is nonnegative. -/
private theorem re_two_cpow_nonneg {z : ℂ} (ht : |z.im| ≤ 2) : 0 ≤ ((2 : ℂ) ^ z).re := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.exp_re]
  apply mul_nonneg (exp_pos _).le
  apply cos_nonneg_of_mem_Icc
  rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_log (by norm_num), Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have h := mul_le_mul_of_nonneg_left ht (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  apply abs_le.mp
  rw [abs_mul, abs_of_nonneg (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  linarith only [pi_gt_three, h, log_two_lt_d9]

/-- At a zero `z` of `ζ` with `0 < Re z` and `|Im z| ≤ 2`, the main terms of the shifted
expansion have norm at most `5 / 16`. -/
private theorem norm_riemannZeta_expansion_le {z : ℂ} (hz : riemannZeta z = 0) (hr : 0 < z.re)
    (ht : |z.im| ≤ 2) :
    ‖(2 : ℂ) ^ z + 1 / 2 + 2 / (z - 1) + z / 24‖ ≤ 5 / 16 := by
  have hu : z.re ≤ 1 := le_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz
  have h3 : ‖z‖ ≤ 3 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos hr]
    linarith
  have h2 : ‖(2 : ℂ) ^ z‖ ≤ 2 := by
    rw [← Complex.ofReal_ofNat 2, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    exact (rpow_le_rpow_of_exponent_le (by norm_num) hu).trans (by simp)
  have hf : ‖powerSumRemainderFactor 1 (-z)‖ ≤ 10 := by
    norm_num [powerSumRemainderFactor, chapter7FallingGammaRatio, Finset.prod_range_succ,
      Nat.factorial, norm_div, norm_mul]
    have h4 : ‖-z - 1‖ ≤ 4 := (norm_sub_le (-z) 1).trans (by simp; linarith)
    have h5 : ‖-z - 2‖ ≤ 5 := (norm_sub_le (-z) 2).trans (by simp; linarith)
    calc
      _ ≤ (3 : ℝ) * 4 * 5 / 6 := by gcongr
      _ = _ := by norm_num
  have h1 : z ≠ 1 := fun h => riemannZeta_one_ne_zero (h ▸ hz)
  rw [two_cpow_add_eq_two_cpow_mul_riemannZeta h1 (by linarith), hz, mul_zero, zero_sub,
    norm_neg, norm_mul, norm_mul]
  calc
    _ ≤ (2 : ℝ) * 10 * (1 / 64) := by gcongr; exact norm_powerSumTail_one_le_of_re_nonneg hr.le
    _ = _ := by norm_num

/-- A zero `z` of `ζ` with `|Im z| ≤ 2` has real part less than `99 / 100`. -/
theorem re_lt_of_riemannZeta_eq_zero_of_abs_im_le_two {z : ℂ} (hz : riemannZeta z = 0)
    (ht : |z.im| ≤ 2) :
    z.re < 99 / 100 := by
  by_contra! hr
  have h1 : z ≠ 1 := fun h => riemannZeta_one_ne_zero (h ▸ hz)
  have hu : z.re ≤ 1 := le_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz
  have hm := norm_riemannZeta_expansion_le hz (by linarith) ht
  rcases le_or_gt (1 / 2) |z.im| with h | h
  · have hq : -(1 / 10) ≤ ((2 : ℂ) / (z - 1)).re := by
      have hd : 1 / 4 ≤ Complex.normSq (z - 1) := by
        rw [Complex.normSq_apply, Complex.sub_im, Complex.one_im, sub_zero]
        nlinarith [sq_nonneg (z - 1).re, sq_abs z.im]
      rw [Complex.div_re]
      norm_num
      rw [le_div_iff₀ (by linarith)]
      linarith
    have he := (Complex.re_le_norm _).trans hm
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re] at he
    linarith only [re_two_cpow_nonneg ht, hq, hr, he]
  · have h2 : ‖(2 : ℂ) ^ z‖ ≤ 2 := by
      rw [← Complex.ofReal_ofNat 2, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
      exact (rpow_le_rpow_of_exponent_le (by norm_num) hu).trans (by simp)
    have h3 : ‖z‖ ≤ 3 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_pos (by linarith : 0 < z.re)]
      linarith
    have hb : ‖z - 1‖ ≤ 51 / 100 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      rw [abs_of_nonpos (sub_nonpos.mpr hu)]
      linarith
    have ht' : ‖2 / (z - 1)‖ ≤ 3 := by
      calc
        _ = ‖((2 : ℂ) ^ z + 1 / 2 + 2 / (z - 1) + z / 24) - ((2 : ℂ) ^ z + 1 / 2) -
            z / 24‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
        _ ≤ 3 := by
          have hs := norm_sub_le ((2 : ℂ) ^ z + 1 / 2 + 2 / (z - 1) + z / 24)
            ((2 : ℂ) ^ z + 1 / 2)
          have hp := norm_add_le ((2 : ℂ) ^ z) (1 / 2)
          norm_num [norm_div] at hp ⊢
          linarith
    rw [norm_div, Complex.norm_two, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h1))] at ht'
    linarith

/-- Away from the pole, `ζ₁(z) = (z - 1) ζ(z)`. This is a corollary of Mathlib's
`riemannZeta_eq_inv_sub_mul`. -/
theorem riemannZeta₁_eq_sub_one_mul {z : ℂ} (hz : z ≠ 1) :
    riemannZeta₁ z = (z - 1) * riemannZeta z := by
  rw [riemannZeta_eq_inv_sub_mul hz, mul_inv_cancel_left₀ (sub_ne_zero.mpr hz)]

/-- Away from `1`, `ζ₁` and `ζ` vanish to the same order. -/
theorem analyticOrderAt_riemannZeta₁_eq {z : ℂ} (hz : z ≠ 1) :
    analyticOrderAt riemannZeta₁ z = analyticOrderAt riemannZeta z := by
  have h : riemannZeta₁ =ᶠ[𝓝 z] (fun s : ℂ => s - 1) * riemannZeta := by
    filter_upwards [eventually_ne_nhds hz] with s hs using riemannZeta₁_eq_sub_one_mul hs
  have h1 : AnalyticAt ℂ (fun s : ℂ => s - 1) z := by fun_prop
  rw [analyticOrderAt_congr h, analyticOrderAt_mul h1 (analyticOn_riemannZeta z hz),
    h1.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hz), zero_add]

/-- On the line `Re z = 2`, `‖ζ₁(z)‖ ≥ ‖z - 1‖ / 4`. -/
theorem norm_sub_one_div_four_le_norm_riemannZeta₁ {z : ℂ} (hz : z.re = 2) :
    ‖z - 1‖ / 4 ≤ ‖riemannZeta₁ z‖ := by
  have hn : z ≠ 1 := by intro h; rw [h] at hz; norm_num at hz
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; norm_num at hz
  have hab : ∀ n : ℕ, ‖1 / (n : ℂ) ^ z‖ = 1 / (n : ℝ) ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | h
    · simp [Complex.zero_cpow hz0]
    rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h), hz]
    norm_num
  have hs : Summable fun n : ℕ => 1 / (n : ℂ) ^ z := by
    apply Summable.of_norm
    simp_rw [hab]
    exact hasSum_zeta_two.summable
  have ht := hs.tsum_eq_add_tsum_ite 1
  rw [← zeta_eq_tsum_one_div_nat_cpow (by linarith : 1 < z.re), Nat.cast_one,
    Complex.one_cpow, div_one] at ht
  have ht' := hasSum_zeta_two.summable.tsum_eq_add_tsum_ite 1
  rw [hasSum_zeta_two.tsum_eq] at ht'
  rw [Nat.cast_one, one_pow, div_one] at ht'
  have hb : ‖riemannZeta z - 1‖ ≤ 3 / 4 := by
    rw [ht, add_sub_cancel_left]
    apply le_trans (norm_tsum_le_tsum_norm ?_)
    · simp_rw [apply_ite norm, norm_zero, hab]
      nlinarith [pi_lt_d2, pi_pos]
    · simp_rw [apply_ite norm, norm_zero, hab]
      apply hasSum_zeta_two.summable.congr_cofinite
      filter_upwards [Set.finite_singleton (1 : ℕ) |>.compl_mem_cofinite] with n hn
      simp [show n ≠ 1 by simpa using hn]
  rw [riemannZeta₁_eq_sub_one_mul hn, norm_mul]
  have h := norm_sub_norm_le (1 : ℂ) (riemannZeta z)
  rw [norm_sub_rev, norm_one] at h
  have hz1 : 1 / 4 ≤ ‖riemannZeta z‖ := by linarith
  calc ‖z - 1‖ / 4 = ‖z - 1‖ * (1 / 4) := by ring
    _ ≤ ‖z - 1‖ * ‖riemannZeta z‖ := mul_le_mul_of_nonneg_left hz1 (norm_nonneg _)

/-- On the line `Re z = 2`, `‖ζ₁(z)‖ ≥ 1 / 4`. -/
theorem one_div_four_le_norm_riemannZeta₁ {z : ℂ} (hz : z.re = 2) : 1 / 4 ≤ ‖riemannZeta₁ z‖ := by
  have h1 : 1 ≤ ‖z - 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    norm_num [hz]
  have h := norm_sub_one_div_four_le_norm_riemannZeta₁ hz
  linarith

/-- For `Re z ≥ -1`, `B ≥ 3` and `‖z‖ + 2 ≤ B`, `‖ζ₁(z)‖ ≤ B ^ 4`. -/
theorem norm_riemannZeta₁_le_pow_four {B : ℝ} (hB : 3 ≤ B) {z : ℂ} (hr : -1 ≤ z.re)
    (hz : ‖z‖ + 2 ≤ B) :
    ‖riemannZeta₁ z‖ ≤ B ^ 4 := by
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 ≤ B := by linarith
  by_cases h1 : z = 1
  · rw [h1, riemannZeta₁_one, norm_one]
    exact one_le_pow₀ hB1
  have h2 : (2 : ℂ) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))
  have hshift := two_cpow_add_eq_two_cpow_mul_riemannZeta h1 (by linarith)
  have hn : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have he : riemannZeta₁ z = (z - 1) + (2 : ℂ) ^ (-z) *
      ((z - 1) * (1 / 2 + z / 24) + 2) +
      (z - 1) * powerSumRemainderFactor 1 (-z) * powerSumTail 1 (-z) 2 := by
    rw [riemannZeta₁_eq_sub_one_mul h1, Complex.cpow_neg]
    field_simp at hshift ⊢
    linear_combination -hshift
  have hp : ‖(2 : ℂ) ^ (-z)‖ ≤ 2 := by
    rw [← Complex.ofReal_ofNat 2, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    refine (rpow_le_rpow_of_exponent_le (by norm_num) (show (-z).re ≤ 1 by simp; linarith)).trans ?_
    simp
  have hf : ‖powerSumRemainderFactor 1 (-z)‖ ≤ B ^ 3 / 6 := by
    have h4 : ‖-z - 1‖ ≤ B := (norm_sub_le (-z) 1).trans (by simp; linarith)
    have h5 : ‖-z - 2‖ ≤ B := (norm_sub_le (-z) 2).trans (by simpa)
    norm_num [powerSumRemainderFactor, chapter7FallingGammaRatio, Finset.prod_range_succ,
      Nat.factorial, norm_div, norm_mul]
    have hz' : ‖z‖ ≤ B := by linarith
    calc
      _ ≤ B * B * B / 6 := by gcongr
      _ = B ^ 3 / 6 := by ring
  have ht : ‖powerSumTail 1 (-z) 2‖ ≤ 1 := by
    refine (norm_powerSumTail_one_le (z := z) (r := -2) (by linarith) (by norm_num)).trans ?_
    norm_num [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hm : ‖z - 1‖ ≤ B := (norm_sub_le z 1).trans (by simp; linarith)
  have hs : ‖1 / 2 + z / 24‖ ≤ B := (norm_add_le _ _).trans (by norm_num; linarith)
  rw [he]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  rw [norm_mul, norm_mul, norm_mul]
  have hg : ‖(z - 1) * (1 / 2 + z / 24) + 2‖ ≤ B * B + 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_two]
    gcongr
  calc
    _ ≤ B + 2 * (B * B + 2) + B * (B ^ 3 / 6) * 1 := by gcongr
    _ ≤ B ^ 4 := by
      have h3 : 3 * B ≤ B ^ 2 := by nlinarith
      have h9 : 9 ≤ B ^ 2 := by nlinarith
      have h4 : 9 * B ^ 2 ≤ B ^ 4 := by nlinarith
      nlinarith

/-- For `Re z ≥ -1`, `B ≥ 64` and `‖z‖ + 2 ≤ B`, `‖ζ₁(z)‖ ≤ B ^ 5`. -/
theorem norm_riemannZeta₁_le_pow_five {B : ℝ} (hB : 64 ≤ B) {z : ℂ} (hr : -1 ≤ z.re)
    (hz : ‖z‖ + 2 ≤ B) :
    ‖riemannZeta₁ z‖ ≤ B ^ 5 := by
  have hB1 : 1 ≤ B := by linarith
  exact (norm_riemannZeta₁_le_pow_four (by linarith) hr hz).trans
    (pow_le_pow_right₀ hB1 (by norm_num))

/-- The order of vanishing of the Riemann zeta function at `z`, as a real number. It is `0` where
`ζ z ≠ 0`. -/
noncomputable def zetaOrder (z : ℂ) : ℝ := analyticOrderNatAt riemannZeta z

/-- The order of vanishing of the Riemann zeta function is nonnegative. -/
theorem zetaOrder_nonneg (z : ℂ) : 0 ≤ zetaOrder z := by
  unfold zetaOrder
  positivity

end MetaMathlibExt
