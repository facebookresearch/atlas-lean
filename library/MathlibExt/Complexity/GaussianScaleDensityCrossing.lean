/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Set MeasureTheory ProbabilityTheory Real

/-- **A centered interval maximizes the probability advantage of a smaller Gaussian scale.**
For centered Gaussians of scales $0<a<b$, put $R^2=2\log(b/a)/(a^{-2}-b^{-2})$ with $R>0$.
The smaller-scale density exceeds the larger precisely for $|x|<R$; they agree just at $|x|=R$.
Among measurable events
the centered interval attains the largest small-minus-large probability difference, namely
$2(\Phi(R/a)-\Phi(R/b))$ for the standard normal distribution function $\Phi$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, gives the standard Gaussian density and
distribution function. For distinct positive scales the unique positive density crossing, the
maximizing centered interval for the small-scale law’s advantage, and its exact probability gap
are proved here. -/
theorem gaussian_scale_density_crossing (a b : NNReal) (ha : 0 < a) (hab : a < b) :
    let A := (a : ℝ)
    let B := (b : ℝ)
    let R := sqrt (2*log (B/A)/(1/A^2-1/B^2))
    let μ := gaussianReal 0 (a^2)
    let ν := gaussianReal 0 (b^2)
    let J := Ioo (-R) R
    0 < R ∧ (∀ x : ℝ, gaussianPDFReal 0 (b^2) x < gaussianPDFReal 0 (a^2) x ↔ |x| < R) ∧
      (∀ x : ℝ, gaussianPDFReal 0 (b^2) x = gaussianPDFReal 0 (a^2) x ↔ |x| = R) ∧
      IsGreatest {v | ∃ S : Set ℝ, MeasurableSet S ∧ v=μ.real S-ν.real S}
        (μ.real J-ν.real J) ∧ μ.real J-ν.real J =
          2*(cdf (gaussianReal 0 1) (R/A)-cdf (gaussianReal 0 1) (R/B)) := by
  intro A B R μ ν J
  have ap : 0 < A := by exact_mod_cast ha
  have ab : A < B := by exact_mod_cast hab
  have bp := ap.trans ab; have hb := ha.trans hab
  have den : 0 < 1/A^2-1/B^2 :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by nlinarith))
  have lp : 0 < log (B/A) := log_pos ((one_lt_div ap).mpr ab)
  have rp : 0 < R := sqrt_pos.mpr (div_pos (by positivity) den)
  have rs : R^2 = 2*log (B/A)/(1/A^2-1/B^2) := sq_sqrt (by positivity)
  have density (s : NNReal) (hs : 0<s) (x : ℝ) : gaussianPDFReal 0 (s^2) x =
      (sqrt (2*π))⁻¹ * exp (-(x^2/(2*(s:ℝ)^2))-log s) := by
    have hr : 0 < (s:ℝ) := by exact_mod_cast hs
    rw [gaussianPDFReal_def]; simp only [sub_zero,NNReal.coe_pow]
    rw [sqrt_mul (by positivity),sqrt_sq hr.le,exp_sub,exp_log hr]; ring
  have cross x : gaussianPDFReal 0 (b^2) x < gaussianPDFReal 0 (a^2) x ↔ |x| < R := by
    rw [density a ha,density b hb,mul_lt_mul_iff_right₀ (by positivity),exp_lt_exp]
    change -(x^2/(2*B^2))-log B < -(x^2/(2*A^2))-log A ↔ _
    have e : |x| < R ↔ x^2 < R^2 := by rw [←sq_abs x]; exact (sq_lt_sq₀ (abs_nonneg x) rp.le).symm
    rw [e,rs,lt_div_iff₀ den,log_div bp.ne' ap.ne']; ring_nf; constructor <;> intro h <;> linarith
  have boundary x : gaussianPDFReal 0 (b^2) x = gaussianPDFReal 0 (a^2) x ↔ |x| = R := by
    rw [density a ha,density b hb,mul_right_inj' (by positivity),exp_injective.eq_iff]
    change -(x^2/(2*B^2))-log B = -(x^2/(2*A^2))-log A ↔ _
    have e : |x| = R ↔ x^2 = R^2 := by
      rw [←sq_abs x]; exact (sq_eq_sq₀ (abs_nonneg x) rp.le).symm
    rw [e,rs,eq_div_iff den.ne',log_div bp.ne' ap.ne']
    ring_nf; constructor <;> intro h <;> linarith
  let d := fun x => gaussianPDFReal 0 (a^2) x-gaussianPDFReal 0 (b^2) x
  have intD : Integrable d := (integrable_gaussianPDFReal ..).sub (integrable_gaussianPDFReal ..)
  have prob (s : NNReal) (hs : 0 < s) (S : Set ℝ) :
      (gaussianReal 0 (s^2)).real S = ∫ x in S, gaussianPDFReal 0 (s^2) x := by
    rw [measureReal_def,gaussianReal_apply_eq_integral _ (pow_ne_zero _ hs.ne'),
      ENNReal.toReal_ofReal (integral_nonneg (fun x => gaussianPDFReal_nonneg ..))]
  have gap S : μ.real S-ν.real S=∫ x in S,d x := by
    rw [prob a ha,prob b hb,integral_sub (integrable_gaussianPDFReal ..).restrict
      (integrable_gaussianPDFReal ..).restrict]
  have band (s : NNReal) (hs : 0<s) : (gaussianReal 0 (s^2)).real J =
      2*cdf (gaussianReal 0 1) (R/(s:ℝ))-1 := by
    have hset : J=Iio R \ Iic (-R) := by ext x; simp [J]
    rw [hset,measureReal_sdiff (fun x hx => lt_of_le_of_lt hx (by linarith)) measurableSet_Iic,
      measureReal_Iio_gaussianReal 0 R (pow_ne_zero _ hs.ne'),←cdf_eq_real,
      cdf_gaussianReal_eq_std 0 (-R) (pow_ne_zero _ hs.ne')]
    simp only [sub_zero,NNReal.coe_pow,sqrt_sq (s.coe_nonneg),neg_div,cdf_gaussianReal_neg]; ring
  refine ⟨rp,cross,boundary,⟨⟨J,measurableSet_Ioo,rfl⟩,?_⟩,?_⟩
  · rintro v ⟨S,hS,rfl⟩; rw [gap,gap,←integral_indicator hS,←integral_indicator measurableSet_Ioo]
    apply integral_mono (intD.indicator hS) (intD.indicator measurableSet_Ioo)
    intro x; change S.indicator d x ≤ J.indicator d x
    by_cases hj : x ∈ J
    · rw [Set.indicator_of_mem hj]; by_cases h : x ∈ S
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]; exact (sub_pos.mpr ((cross x).mpr (abs_lt.mpr hj))).le
    · rw [Set.indicator_of_notMem hj]; by_cases h : x ∈ S
      · rw [Set.indicator_of_mem h]; exact sub_nonpos.mpr (le_of_not_gt
          (fun e => hj (abs_lt.mp ((cross x).mp e))))
      · rw [Set.indicator_of_notMem h]
  · rw [band a ha,band b hb]; ring

end MathlibExt.Probability
