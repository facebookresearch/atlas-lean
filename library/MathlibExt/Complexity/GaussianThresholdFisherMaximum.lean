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
open ProbabilityTheory MeasureTheory Set Real
open scoped NNReal

/-- **A threshold at the mean retains the most Gaussian location information among threshold bits.**
At offset $t$ from the mean and unit variance, binary Fisher information for a location
shift is $\varphi(t)^2/[\Phi(t)(1-\Phi(t))]$. Its largest value across thresholds is
$2/\pi$, attained at offset zero. The statement includes the Gaussian overlap inequality
$\Phi(t)(1-\Phi(t))\ge e^{-t^2}/4$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, defines the standard normal density and
distribution function. The Fisher information retained by one threshold bit for the location of
a unit-variance Gaussian, the sharp upper bound 2/π and its attainment by thresholding at the
mean are proved here rather than attributed to that notation. -/
theorem gaussian_threshold_fisher_maximum :
    let F := cdf (gaussianReal 0 1)
    let p := gaussianPDFReal 0 1
    let I := fun t : ℝ => (deriv (fun μ => F (t-μ)) 0)^2*(1/F t+1/(1-F t))
    (∀ t,exp (-t^2)/4≤F t*(1-F t) ∧ I t=p t^2/(F t*(1-F t))) ∧
      IsGreatest (Set.range I) (2/π) ∧ I 0=2/π := by
  intro F p I
  let g := fun (m : ℝ) => gaussianPDFReal m 1
  let ν := volume.restrict (Iic (0:ℝ))
  have int m : Integrable (g m) ν := (integrable_gaussianPDFReal _ _).restrict
  have mass m : (∫ x,g m x ∂ν)=F (-m) := by
    rw [←show cdf (gaussianReal m 1) 0=F (-m) by
      simpa [F] using cdf_gaussianReal_eq_std m 0 (v := 1) one_ne_zero]
    rw [cdf_eq_real,measureReal_def,gaussianReal_apply_eq_integral m one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
        (fun x _ => gaussianPDFReal_nonneg _ _ _))]
  have pos t : 0<F t := lt_of_le_of_lt (cdf_nonneg _ _)
    (strictMono_cdf_gaussianReal 0 (v := 1) one_ne_zero (by linarith : t-1<t))
  have sym t : F (-t)=1-F t := cdf_gaussianReal_neg _
  have dens t y : g t y*g (-t) y=(exp (-t^2/2)*p y)^2 := by
    dsimp [g,p,gaussianPDFReal]; rw [mul_pow,←exp_nat_mul]; ring_nf
    simp_rw [mul_assoc,←exp_add]; ring_nf
    rw [sq (exp _),mul_assoc _ (exp _),←exp_add,←exp_add]; ring_nf
  have overlap t : exp (-t^2)/4≤F t*(1-F t) := by
    let a := sqrt (F t); let b := sqrt (F (-t))
    have ap : 0<a := sqrt_pos.mpr (pos _); have bp : 0<b := sqrt_pos.mpr (pos _)
    have a2 : a^2=F t := sq_sqrt (pos _).le; have b2 : b^2=F (-t) := sq_sqrt (pos _).le
    let c := exp (-t^2/2)
    have point y : (2*a*b*c)*p y≤a^2*g t y+b^2*g (-t) y := by
      have l := sq_nonneg (a*sqrt (g t y)-b*sqrt (g (-t) y))
      have g0 m : 0≤g m y := gaussianPDFReal_nonneg ..
      have prod : sqrt (g t y)*sqrt (g (-t) y)=c*p y := by
        rw [←sqrt_mul (g0 t),dens,sqrt_sq (mul_nonneg (exp_pos _).le (gaussianPDFReal_nonneg ..))]
      have ident : (a*sqrt (g t y)-b*sqrt (g (-t) y))^2=
          a^2*(sqrt (g t y))^2+b^2*(sqrt (g (-t) y))^2-2*a*b*(sqrt (g t y)*sqrt (g (-t) y)) := by
        ring
      rw [sq_sqrt (g0 t),sq_sqrt (g0 (-t)),prod] at ident; linarith only [l,ident]
    have le := integral_mono ((int 0).const_mul (2*a*b*c))
      (((int t).const_mul (a^2)).add ((int (-t)).const_mul (b^2))) point
    change (∫ y,2*a*b*c*g 0 y ∂ν) ≤ ∫ y,(a^2*g t y+b^2*g (-t) y) ∂ν at le
    rw [integral_add ((int t).const_mul _) ((int (-t)).const_mul _),
      integral_const_mul,integral_const_mul,integral_const_mul,mass,mass,mass] at le
    simp only [neg_neg,neg_zero] at le
    have half : F 0=1/2 := cdf_gaussianReal_zero
    have bound : c≤2*a*b := by
      rw [←a2,←b2,half] at le
      apply (le_of_mul_le_mul_left (a := a*b) _ (mul_pos ap bp)); linarith only [le]
    have ex : c^2=exp (-t^2) := by dsimp [c]; rw [sq,←exp_add]; congr 1; ring
    have sqb := sq_le_sq' (by
      dsimp [c]; nlinarith only [exp_pos (-t^2/2),mul_pos ap bp] : -(2*a*b)≤c) bound
    rw [ex] at sqb; rw [←sym,←a2,←b2]; nlinarith only [sqb]
  have form t : I t=p t^2/(F t*(1-F t)) := by
    have der := (hasDerivAt_stdNormal_cdf (t-0)).comp 0
      ((hasDerivAt_const (0:ℝ) t).sub (hasDerivAt_id 0))
    have e : deriv (fun μ => F (t-μ)) 0= -p t := by simpa [F,p,Function.comp_def] using der.deriv
    dsimp only [I]; rw [e]
    field_simp [(pos t).ne',show 1-F t≠0 by rw [←sym]; exact (pos _).ne']; ring
  have density t : p t^2=exp (-t^2)/(2*π) := by
    dsimp [p,gaussianPDFReal]
    rw [mul_pow,inv_pow,sq_sqrt (by positivity),sq,←exp_add]; simp; ring_nf
  have at0 : I 0=2/π := by rw [form,density,show F 0=1/2 from cdf_gaussianReal_zero]; norm_num; ring
  refine ⟨fun t => ⟨overlap t,form t⟩,⟨⟨0,at0⟩,?_⟩,at0⟩
  rintro _ ⟨t,rfl⟩; rw [form,density]; have z : 0<1-F t := sym t ▸ pos _
  apply (div_le_iff₀ (mul_pos (pos _) z)).mpr; apply (div_le_iff₀ (by positivity : 0<2*π)).mpr
  field_simp [pi_pos.ne']
  nlinarith only [overlap t,pi_pos,mul_le_mul_of_nonneg_right (overlap t) pi_pos.le]

end MathlibExt.Probability
