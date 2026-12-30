/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries

/-!
# Integer samples of a Fourier transform

Poisson summation applied to an autocorrelation keeps all the shifted products
that arise from squaring the periodization, not just its diagonal.
-/

namespace SchwartzMap

open Complex MeasureTheory
open scoped FourierTransform ComplexConjugate SchwartzMap

private lemma fourier_autocorrelation (f g : 𝓢(ℝ, ℂ)) (hg : ∀ x, g x = conj (f (-x))) (m : ℝ) :
    𝓕 (convolution (ContinuousLinearMap.mul ℂ ℂ) f g) m = (↑(‖𝓕 f m‖ ^ 2) : ℂ) := by
  rw [fourier_convolution_apply, Real.fourier_mul_convolution_eq f.integrable g.integrable]
  have hfg : 𝓕 (⇑g) m = conj (𝓕 (⇑f) m) := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_conj,
      ← integral_neg_eq_self (fun x : ℝ ↦ cexp (↑(-2 * Real.pi * x * m) * I) • g x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [hg, smul_eq_mul, ← Complex.exp_conj, map_ofNat]
  rw [hfg, Complex.mul_conj, Complex.normSq_eq_norm_sq, fourier_coe]

/-- **Fourier samples and integer shifts.** For a complex Schwartz function on the line,
let `s` be any finite set of integer frequencies and `r` a finite set containing every integer
shift for which the support overlaps its translate. The sum of squared absolute values of the
Fourier transform on `s` is at most the real part of the sum of the correlations on `r`. -/
public theorem sum_norm_sq_fourier_le (f : 𝓢(ℝ, ℂ)) (s r : Finset ℤ)
    (hr : ∀ n : ℤ, n ∉ r → ∀ x : ℝ, f x = 0 ∨ f (x - n) = 0) :
    ∑ m ∈ s, ‖𝓕 f m‖ ^ 2 ≤ (∑ n ∈ r, ∫ x : ℝ, f x * conj (f (x - n))).re := by
  let g := postcompCLM Complex.conjCLE.toContinuousLinearMap
    (compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.neg ℝ) f)
  have hg : ∀ x, g x = conj (f (-x)) := fun _ ↦ rfl
  let h := convolution (ContinuousLinearMap.mul ℂ ℂ) f g
  have hh (n : ℤ) : h n = ∫ x : ℝ, f x * conj (f (x - n)) := by
    simp only [h, convolution_apply, MeasureTheory.convolution, ContinuousLinearMap.mul_apply', hg,
      neg_sub]
  have hsum : Summable fun m : ℤ ↦ 𝓕 h m :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (((𝓕 h).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)
  have hp := h.tsum_eq_tsum_fourier 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one, hh] at hp
  rw [tsum_eq_sum (s := r) (fun n hn ↦ ?_)] at hp
  · have he := Complex.hasSum_re (hp.symm ▸ hsum.hasSum : HasSum (fun m : ℤ ↦ 𝓕 h m)
        (∑ n ∈ r, ∫ x : ℝ, f x * conj (f (x - n))))
    simp only [h, fourier_autocorrelation f g hg, ofReal_re] at he
    exact sum_le_hasSum s (fun _ _ ↦ sq_nonneg _) he
  · have hz : (fun x : ℝ ↦ f x * conj (f (x - n))) = fun _ ↦ 0 := by
      funext x
      rcases hr n hn x with hx | hx <;> simp [hx]
    rw [hz, integral_zero]

end SchwartzMap
