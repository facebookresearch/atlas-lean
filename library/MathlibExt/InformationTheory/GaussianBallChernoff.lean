/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace InformationTheory

open MeasureTheory ProbabilityTheory Real Finset

/-- **A quadratic Chernoff tilt bounds a Gaussian small-ball probability.**
Let $Z$ have $d>0$ independent standard normal coordinates, and set $T=\sum_i Z_i^2$.
For a squared radius $0<r\le d$, the probability of $T\le r$ is at most
$\exp((d-r)/2)(\sqrt{r/d})^d$. More generally every $s\ge0$ gives the upper bound
$e^{sr}(1/\sqrt{1+2s})^d$. The left-tail choice is $s=(d/r-1)/2$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.16(a), p. 333. The exercise asks for a Chernoff
estimate of a centered standard Gaussian ball. The bound in the squared-radius range $0<r\le d$,
including the admissible exponential tilts, is proved here; this range is not credited to the
printed display. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem gaussian_ball_chernoff (d : ℕ) {r : ℝ} (hr : 0 < r) (hd : r ≤ d) :
    let μ := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
    let T := fun z : Fin d → ℝ => ∑ i, (z i) ^ 2
    let p := μ.real {z | T z ≤ r}
    (∀ s : ℝ, 0 ≤ s → p ≤ exp (s * r) * (1 / √(1 + 2 * s)) ^ d) ∧
      p ≤ exp (((d : ℝ) - r) / 2) * (√(r / d)) ^ d := by
  intro μ T p
  let G := gaussianReal 0 1
  have one s (hs : 0≤s) : (∫ x, exp (-s*x^2) ∂G) = 1/√(1+2*s) := by
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
    have e x : gaussianPDFReal 0 1 x * exp (-s*x^2) = (√(2*π))⁻¹*exp (-(s+1/2)*x^2) := by
      simp only [gaussianPDFReal_def,sub_zero,NNReal.coe_one,mul_one,mul_assoc,← exp_add]
      congr 2; ring
    simp only [smul_eq_mul,e,integral_const_mul,integral_gaussian]
    have hp : 0<s+1/2 := by linarith
    have p2 : 0<2*π := by positivity
    have eq : π/(s+1/2)=(2*π)/(1+2*s) := by field_simp; ring
    rw [eq,sqrt_div p2.le]; field_simp [(sqrt_pos.mpr p2).ne']
  have bd s (hs : 0≤s) : p ≤ exp (s*r)*(1/√(1+2*s))^d := by
    let f := fun z : Fin d → ℝ => exp (-s*T z)
    have fac z : f z=∏ i, exp (-s*(z i)^2) := by dsimp [f,T]; rw [mul_sum,Real.exp_sum]
    have ii : Integrable f μ := by
      apply Integrable.mono' (integrable_const 1)
      · exact (show Continuous f by dsimp [f,T]; fun_prop).aestronglyMeasurable
      · filter_upwards with z
        rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
        exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
           (neg_nonpos.mpr hs) (sum_nonneg fun _ _ => sq_nonneg _))
    have moment : (∫ z, f z ∂μ) = (1/√(1+2*s))^d := by
      simp_rw [fac]
      rw [integral_fintype_prod_eq_pow (ι := Fin d) (μ := G) (fun t : ℝ => exp (-s*t^2))]
      simp only [Fintype.card_fin]
      rw [one s hs]
    have le := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun z => (exp_pos (-s*T z)).le) ii (exp (-s*r))
    have sub : {z | T z ≤ r} ⊆ {z | exp (-s*r) ≤ f z} :=
      fun z hz => exp_le_exp.mpr (mul_le_mul_of_nonpos_left hz (neg_nonpos.mpr hs))
    have comp := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) sub) (exp_pos _).le).trans le
    rw [moment] at comp
    have h := mul_le_mul_of_nonneg_left comp (exp_pos (s*r)).le
    rw [← mul_assoc,← exp_add,show s*r+-s*r=0 by ring,exp_zero,one_mul] at h; exact h
  let s := ((d:ℝ)/r-1)/2
  have dp : 0<(d:ℝ) := hr.trans_le hd
  have sp : 0≤s := by dsimp [s]; have := (one_le_div hr).mpr hd; linarith
  have sr : s*r=((d:ℝ)-r)/2 := by dsimp [s]; field_simp
  have sc : 1+2*s=(d:ℝ)/r := by dsimp [s]; ring
  refine ⟨bd,?_⟩; have h := bd s sp; rw [sr,sc,sqrt_div dp.le] at h; rw [sqrt_div hr.le]
  simpa only [one_div,inv_div] using h

end InformationTheory
