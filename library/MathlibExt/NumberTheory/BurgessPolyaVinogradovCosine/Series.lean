/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BurgessPolyaVinogradovCosine.Coefficients
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import MathlibExt.Analysis.Fourier.Fejer

/-!
# Absolute convergence and logarithmic moment of the cosine expansion

Suppose the mean of `|cos t - k|` over `[0, 2π]` is `1 - k`. There is an absolutely
summable sequence of nonconstant cosine coefficients with finite absolute logarithmic
moment that gives the expansion at every real argument. Its sum is zero because the
constant term equals the value at zero.
-/

open Real Finset intervalIntegral

namespace MetaMathlibExt.AbsoluteCosine

private theorem tail_sq (m : ℕ) :
    ∑ i ∈ range m, ((1 : ℝ) / (↑(i + 3) : ℝ)) ^ 2 ≤ 0.4 := by
  have h := hasSum_zeta_two.summable.sum_le_tsum (range (3 + m)) (fun i _ => by positivity)
  rw [hasSum_zeta_two.tsum_eq, sum_range_add] at h
  norm_num [sum_range_succ, Nat.add_comm 3] at h
  simp only [Nat.cast_add, Nat.cast_ofNat, one_div, inv_pow]
  nlinarith [pi_lt_d4, pi_pos]

private theorem tail_log_sq (m : ℕ) :
    ∑ i ∈ range m, (log ↑(i + 3) / (↑(i + 3) : ℝ)) ^ 2 ≤ 2 := by
  cases m with
  | zero => simp
  | succ m =>
    let f (x : ℝ) := (log x / x) ^ 2
    let F (x : ℝ) := -(log x ^ 2 + 2 * log x + 2) / x
    have hanti : AntitoneOn f (Set.Icc 3 (3 + (m : ℝ))) := by
      intro a ha b hb hab
      have ha' : exp 1 ≤ a := by linarith [ha.1, exp_one_lt_d9]
      have h := log_div_self_antitoneOn ha' (ha'.trans hab) hab
      exact pow_le_pow_left₀ (div_nonneg (log_nonneg (by linarith [hb.1]))
        (by linarith [hb.1])) h _
    have hm := hanti.sum_le_integral
    have hd (x : ℝ) (hx : x ∈ Set.uIcc 3 (3 + (m : ℝ))) : HasDerivAt F (f x) x := by
      rw [Set.uIcc_of_le (by simp)] at hx
      have hp : 0 < x := by linarith [hx.1]
      have hl := hasDerivAt_log hp.ne'
      convert ((((hl.pow 2).add (hl.const_mul 2)).add_const 2).neg.div
        (hasDerivAt_id' x) hp.ne') using 1
      dsimp [f]
      field_simp
      ring
    rw [integral_eq_sub_of_hasDerivAt hd (AntitoneOn.intervalIntegrable (by
      rw [Set.uIcc_of_le (by simp)]; exact hanti))] at hm
    have hF : F (3 + m) ≤ 0 := by
      unfold F
      have : 0 ≤ log (3 + (m : ℝ)) := log_nonneg (by linarith [(Nat.cast_nonneg (α := ℝ) m)])
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
    rw [sum_range_succ']
    have eq (i : ℕ) : (↑(i + 1 + 3) : ℝ) = 3 + ↑(i + 1) := by push_cast; ring
    simp only [eq, zero_add, Nat.cast_ofNat]
    change (∑ i ∈ range m, f (3 + ↑(i + 1))) + _ ≤ _
    have hf : F 3 = -(log 3 ^ 2 + 2 * log 3 + 2) / 3 := rfl
    nlinarith [log_three_lt_d9, log_three_gt_d9]

private theorem cauchy (m : ℕ) (c w : ℕ → ℝ) {B : ℝ}
    (he : ∑ i ∈ range m, (↑(i + 3) * c (i + 3)) ^ 2 ≤ 0.358)
    (hw : ∑ i ∈ range m, (w (i + 3) / ↑(i + 3)) ^ 2 ≤ B) :
    (∑ i ∈ range m, |c (i + 3)| * w (i + 3)) ^ 2 ≤ 0.358 * B := by
  have hy := sum_mul_sq_le_sq_mul_sq (range m) (fun i => ↑(i + 3) * |c (i + 3)|)
    (fun i => w (i + 3) / ↑(i + 3))
  have h (i : ℕ) : ↑(i + 3) * |c (i + 3)| * (w (i + 3) / ↑(i + 3)) =
      |c (i + 3)| * w (i + 3) := by field_simp
  simp only [h, mul_pow, sq_abs] at hy
  simp only [mul_pow] at he
  exact hy.trans (mul_le_mul he hw (by positivity) (by norm_num))

private theorem moments (c : ℕ → ℝ)
    (h1 : 0.39 ≤ -c 1) (h1' : -c 1 ≤ 0.43) (h2 : 0.35 ≤ c 2) (h2' : c 2 ≤ 0.37)
    (he : ∀ s : Finset ℕ, ∑ j ∈ s, (↑(j + 1) * c (j + 1)) ^ 2 ≤ 1) :
    Summable (fun j : ℕ => |c (j + 1)|) ∧ (∑' j : ℕ, |c (j + 1)|) ≤ 1.18 ∧
    Summable (fun j : ℕ => |c (j + 1)| * log ↑(j + 1)) ∧
    (∑' j : ℕ, |c (j + 1)| * log ↑(j + 1)) ≤ 1.11 := by
  have htail (m : ℕ) : ∑ i ∈ range m, (↑(i + 3) * c (i + 3)) ^ 2 ≤ 0.358 := by
    have h := he (range (2 + m))
    rw [sum_range_add] at h
    have eq (i : ℕ) : 2 + i + 1 = i + 3 := by omega
    simp only [eq, sum_range_succ, range_zero, sum_empty, zero_add, Nat.cast_one, one_mul,
      show (1 : ℕ) + 1 = 2 by rfl, Nat.cast_ofNat] at h
    nlinarith
  have hsum (m : ℕ) : ∑ i ∈ range m, |c (i + 3)| ≤ 0.38 := by
    have h := cauchy m c (fun _ => 1) (htail m) (tail_sq m)
    simp only [mul_one] at h
    nlinarith
  have hw (m : ℕ) : ∑ i ∈ range m, |c (i + 3)| * log ↑(i + 3) ≤ 0.85 := by
    have h := cauchy m c (fun i => log i) (htail m) (tail_log_sq m)
    nlinarith
  have hs := summable_of_sum_range_le (fun i => abs_nonneg (c (i + 3))) hsum
  have ht := summable_of_sum_range_le (fun i => mul_nonneg (abs_nonneg (c (i + 3)))
    (log_natCast_nonneg (i + 3))) hw
  have hu : Summable (fun i : ℕ => |c (i + 1)|) := (summable_nat_add_iff 2).mp hs
  have hv : Summable (fun i : ℕ => |c (i + 1)| * log ↑(i + 1)) := (summable_nat_add_iff 2).mp ht
  refine ⟨hu, ?_, hv, ?_⟩
  · rw [← hu.sum_add_tsum_nat_add 2]
    norm_num [sum_range_succ, abs_of_nonpos (show c 1 ≤ 0 by linarith),
      abs_of_nonneg (show 0 ≤ c 2 by linarith)]
    linarith [hs.tsum_le_of_sum_range_le hsum]
  · rw [← hv.sum_add_tsum_nat_add 2]
    norm_num [sum_range_succ, abs_of_nonneg (show 0 ≤ c 2 by linarith)]
    have ht' := ht.tsum_le_of_sum_range_le hw
    simp only [Nat.cast_add, Nat.cast_ofNat, add_assoc,
      show (2 : ℝ) + 1 = 3 by norm_num] at ht' ⊢
    nlinarith [log_two_lt_d9, log_two_gt_d9]

private theorem periodic (k : ℝ) :
    Function.Periodic (fun t : ℝ => (↑|cos t - k| : ℂ)) (2 * π) := by
  intro t
  simp [cos_add_two_pi]

private noncomputable def wave (k : ℝ) : C(AddCircle (2 * π), ℂ) where
  toFun := (periodic k).lift
  continuous_toFun := continuous_quot_lift _ (by fun_prop)

private theorem wave_coe (k x : ℝ) : wave k (x : AddCircle (2 * π)) = ↑|cos x - k| :=
  (periodic k).lift_coe x

private local instance instPeriod : Fact (0 < 2 * π) := ⟨by positivity⟩

private theorem character (n : ℤ) (t : ℝ) :
    fourier n (t : AddCircle (2 * π)) =
      (↑(cos (n * t)) : ℂ) + ↑(sin (n * t)) * Complex.I := by
  rw [MathlibExt.Analysis.FourierConvergenceWanted.Analysis.fourier_coe_two_pi,
    ← Complex.exp_ofReal_mul_I]
  congr 1
  push_cast
  ring

private theorem wave_coeff (k : ℝ) (n : ℤ) :
    fourierCoeff (wave k) n =
      ↑((2 / π * ∫ t in (0 : ℝ)..π, |cos t - k| * cos (n * t)) / 2) := by
  let f (t : ℝ) := fourier (-n) (t : AddCircle (2 * π)) • wave k (t : AddCircle (2 * π))
  have hf : Continuous f := by unfold f; fun_prop
  have hr := integral_comp_neg (a := 0) (b := π) f
  rw [neg_zero] at hr
  have hh (t : ℝ) : f (-t) + f t = 2 * (↑(|cos t - k| * cos (n * t)) : ℂ) := by
    simp only [f, smul_eq_mul, wave_coe, character, Int.cast_neg, neg_mul, mul_neg, neg_neg,
      cos_neg, sin_neg, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  rw [fourierCoeff_eq_intervalIntegral _ _ (-π), show -π + 2 * π = π by ring]
  change (1 / (2 * π)) • (∫ t in -π..π, f t) = _
  rw [← integral_add_adjacent_intervals (b := 0) (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _), ← hr, ← integral_add (Continuous.intervalIntegrable
      (by fun_prop) _ _) (hf.intervalIntegrable _ _)]
  simp_rw [hh]
  rw [integral_const_mul, integral_ofReal, Complex.real_smul]
  push_cast
  ring

private theorem invert {k : ℝ} (h : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |cos t - k| = 1 - k)
    (c : ℕ → ℝ) (hc : ∀ n, c n = 2 / π * ∫ t in (0 : ℝ)..π, |cos t - k| * cos (n * t))
    (hs : Summable (fun j : ℕ => |c (j + 1)|)) (x : ℝ) :
    HasSum (fun j : ℕ => c (j + 1) * cos (↑(j + 1) * x)) (|cos x - k| - (1 - k)) := by
  have hp (n : ℕ) : fourierCoeff (wave k) (n : ℤ) = ↑(c n / 2) := by
    simp only [wave_coeff, Int.cast_natCast, hc]
  have hn (n : ℕ) : fourierCoeff (wave k) (-(n : ℤ)) = ↑(c n / 2) := by
    simp only [wave_coeff, Int.cast_neg, Int.cast_natCast, neg_mul, cos_neg, hc]
  have hz : fourierCoeff (wave k) 0 = ↑(1 - k) := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, ← h]
    simp only [neg_zero, fourier_zero, one_smul, wave_coe, zero_add, integral_ofReal,
      Complex.real_smul, one_div, Complex.ofReal_mul]
  have hm : Summable (fun n => (↑(c n / 2) : ℂ)) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_norm_bounded hs (fun j => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg (c (j + 1))])
  have hf : Summable (fourierCoeff (wave k)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    simp only [hp, hn, hm, and_self]
  have hu := (Complex.hasSum_re (has_pointwise_sum_fourier_series_of_summable hf
    (x : AddCircle (2 * π)))).nat_add_neg
  simp only [wave_coe, hz, fourier_zero, smul_eq_mul, mul_one, Complex.ofReal_re] at hu
  refine (hasSum_nat_add_iff (f := fun n : ℕ =>
    (fourierCoeff (wave k) n * fourier n (x : AddCircle (2 * π))).re +
    (fourierCoeff (wave k) (-↑n) * fourier (-↑n) (x : AddCircle (2 * π))).re)
      (g := |cos x - k| - (1 - k)) 1).mpr ?_ |>.congr_fun ?_
  · simpa only [sum_range_one, Nat.cast_zero, neg_zero, hz, fourier_zero, mul_one,
      Complex.ofReal_re, show |cos x - k| - (1 - k) + (1 - k + (1 - k)) =
        |cos x - k| + (1 - k) by ring] using hu
  · intro j
    simp only [hp, hn, character, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero, Int.cast_neg, Int.cast_natCast,
      neg_mul, cos_neg]
    ring

/-- Suppose the mean of `|cos t - k|` over `[0, 2π]` is `1 - k`. There is a real
sequence `c` such that for every real `x`, the cosine series with coefficient `c j` at
frequency `j + 1` sums to `|cos x - k| - (1 - k)`. The coefficients sum to zero, with
`c 0 ≤ -0.39` and `c 1 ≥ 0.35`. The series of absolute values and of absolute values
weighted by `log (j + 1)` converge with sums at most `1.18` and `1.11`, respectively. -/
public theorem expansion {k : ℝ}
    (h : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), |cos t - k| = 1 - k) :
    ∃ c : ℕ → ℝ, (∀ x : ℝ, HasSum (fun j : ℕ => c j * cos (↑(j + 1) * x))
      (|cos x - k| - (1 - k))) ∧ HasSum c 0 ∧ 0.39 ≤ -c 0 ∧ 0.35 ≤ c 1 ∧
      Summable (fun j => |c j|) ∧ (∑' j, |c j|) ≤ 1.18 ∧
      Summable (fun j => |c j| * log ↑(j + 1)) ∧ (∑' j, |c j| * log ↑(j + 1)) ≤ 1.11 := by
  let c (n : ℕ) := 2 / π * ∫ t in (0 : ℝ)..π, |cos t - k| * cos (n * t)
  obtain ⟨hk, hk'⟩ := shift_bounds h
  obtain ⟨⟨h1, h1', h2, h2'⟩, he⟩ := coefficient_bounds hk hk'
  have hm := moments c h1 h1' h2 h2' he
  have hi := invert h c (fun _ => rfl) hm.1
  refine ⟨fun j => c (j + 1), hi, ?_, h1, h2, hm⟩
  simpa only [cos_zero, mul_zero, mul_one, abs_of_nonneg (by linarith : 0 ≤ 1 - k), sub_self]
    using hi 0

end MetaMathlibExt.AbsoluteCosine
