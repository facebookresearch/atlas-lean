/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real MeasureTheory ProbabilityTheory
open scoped NNReal

private lemma normal_fourth : (∫ z : ℝ, z^4 ∂gaussianReal 0 1)=3 := by
  let F := fun t : ℝ => exp (t^2/2)
  have df t : HasDerivAt F (t*F t) t := by
    have d := ((((hasDerivAt_id t).pow 2).div_const 2).exp); convert d using 1 <;> simp [F]; ring
  have d2 t : HasDerivAt (fun u => u*F u) ((1+t^2)*F t) t := by
    have h := (hasDerivAt_id t).mul (df t)
    change HasDerivAt (fun u => u*F u) _ t at h
    convert h using 1; dsimp; ring
  have d3 t : HasDerivAt (fun u => (1+u^2)*F u) ((3*t+t^3)*F t) t := by
    have h := (((hasDerivAt_id t).pow 2).const_add 1).mul (df t)
    change HasDerivAt (fun u => (1+u^2)*F u) _ t at h
    convert h using 1; dsimp; ring
  have d4 : HasDerivAt (fun u => (3*u+u^3)*F u) 3 0 := by
    have h := (((hasDerivAt_id (0:ℝ)).const_mul 3).add ((hasDerivAt_id 0).pow 3)).mul (df 0)
    change HasDerivAt (fun u => (3*u+u^3)*F u) _ 0 at h
    convert h using 1; norm_num [F]
  have eq : (∫ z : ℝ, z^4 ∂gaussianReal 0 1) = iteratedDeriv 4 (mgf id (gaussianReal 0 1)) 0 := by
    rw [iteratedDeriv_mgf_zero] <;> simp
  rw [eq,mgf_id_gaussianReal]
  simp only [NNReal.coe_one,one_mul,zero_mul,zero_add]
  change iteratedDeriv 4 F 0=3
  have one : deriv F=fun t => t*F t := funext fun t => (df t).deriv
  rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_one,one,
    show deriv (fun u => u*F u)=_ from funext fun t => (d2 t).deriv,
    show deriv (fun u => (1+u^2)*F u)=_ from funext fun t => (d3 t).deriv,d4.deriv]

/-- **Moments of a log ratio of rescaled Gaussian densities.**
Let $-1<r<1$, $a=1+r$ and $b=1-r$. For real $x,y$ let $l(x,y)$ be the logarithm of the ratio of
the product of the centered Gaussian densities with variances $a$ and $b$, evaluated at
$\sqrt a\,x$ and $\sqrt b\,y$, to the product of the standard Gaussian densities at the same two
points. Put $c=-\log(1-r^2)/2$. Then the iterated integral of $l(x,y)$ over two independent
standard normal variables $x$ and $y$ equals $c$, and the iterated integral of $(l(x,y)-c)^2$
equals $r^2$. The case $r=0$ is included.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §19.5, (19.32), pp. 388–389. The display states the variance of the
information density of a jointly Gaussian pair, with the logarithm-base conversion factor. In
sum and difference coordinates of a standardized pair with correlation $r$, $l$ plays the role
of that information density; this identification is not proved here. The computation of the
two moments is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem gaussian_rescaled_log_ratio_moments (r : ℝ) (hr : -1 < r) (h1 : r < 1) :
    let a := Real.toNNReal (1 + r)
    let b := Real.toNNReal (1 - r)
    let G := gaussianReal 0 1
    let l := fun x y => log ((gaussianPDFReal 0 a (√(a : ℝ) * x) *
      gaussianPDFReal 0 b (√(b : ℝ) * y))/
      (gaussianPDFReal 0 1 (√(a : ℝ) * x) * gaussianPDFReal 0 1 (√(b : ℝ) * y)))
    let c := -log (1 - r ^ 2) / 2
    (∫ x, ∫ y, l x y ∂G ∂G) = c ∧ (∫ x, ∫ y, (l x y - c) ^ 2 ∂G ∂G) = r ^ 2 := by
  intro a b G l c
  have ap : 0<1+r := by linarith
  have bp := sub_pos.mpr h1
  have av : (a:ℝ)=1+r := Real.coe_toNNReal _ ap.le
  have bv : (b:ℝ)=1-r := Real.coe_toNNReal _ bp.le
  have lr (v : ℝ≥0) (vp : 0<v) (x : ℝ) :
      log (gaussianPDFReal 0 v (√(v:ℝ)*x)/gaussianPDFReal 0 1 (√(v:ℝ)*x)) =
      -log (v:ℝ)/2+((v:ℝ)-1)*x^2/2 := by
    have v0 : 0<(v:ℝ) := vp; have pos : 0<2*π*(v:ℝ) := by positivity
    simp only [gaussianPDFReal_def,sub_zero,NNReal.coe_one,mul_one,mul_div_mul_comm,
      inv_div_inv,← exp_sub]
    rw [log_mul (div_pos (sqrt_pos.mpr (by positivity)) (sqrt_pos.mpr pos)).ne' (exp_pos _).ne',
      log_div (sqrt_pos.mpr (by positivity)).ne' (sqrt_pos.mpr pos).ne',
      log_sqrt (by positivity),log_sqrt pos.le,
      log_mul (by positivity : 2*π≠0) v0.ne',log_exp,mul_pow,sq_sqrt v0.le]; field_simp; ring
  have row x y : l x y=c+(r/2)*(x^2-y^2) := by
    dsimp only [l]
    rw [mul_div_mul_comm,log_mul
      (div_pos (gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr ap).ne')
        (gaussianPDFReal_pos _ _ _ one_ne_zero)).ne'
      (div_pos (gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr bp).ne')
        (gaussianPDFReal_pos _ _ _ one_ne_zero)).ne',
      lr _ (Real.toNNReal_pos.mpr ap),lr _ (Real.toNNReal_pos.mpr bp),av,bv]
    dsimp only [c]
    rw [show 1-r^2=(1+r)*(1-r) by ring,log_mul ap.ne' bp.ne']
    ring
  have e2 : (∫ x : ℝ,x^2 ∂G)=1 := by
    have h := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    rw [variance_id_gaussianReal] at h
    simpa [G,id_eq,integral_id_gaussianReal] using h.symm
  have i2 : Integrable (fun x : ℝ => x^2) G :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have i4 : Integrable (fun x : ℝ => x^4) G := by
    exact integrable_pow_of_mem_interior_integrableExpSet (X := id) (by simp [G]) 4
  have poly (k a b : ℝ) : (∫ x : ℝ,k+a*x^2+b*x^4 ∂G)=k+a+3*b := by
    have ii : Integrable (fun x : ℝ => k+a*x^2) G := (integrable_const _).add (i2.const_mul _)
    rw [integral_add ii (i4.const_mul _),integral_add (integrable_const _) (i2.const_mul _),
      integral_const_mul,integral_const_mul,integral_const,e2,normal_fourth]
    simp
    ring
  have mean x : (∫ y,l x y ∂G)=c-r/2+(r/2)*x^2+0*x^4 := by
    simp_rw [row,show ∀ y : ℝ,c+r/2*(x^2-y^2)=(c+r/2*x^2)+(-r/2)*y^2+0*y^4 by intro; ring,poly]
    ring
  have var x : (∫ y,(l x y-c)^2 ∂G)=3*(r/2)^2+(-2*(r/2)^2)*x^2+(r/2)^2*x^4 := by
    simp_rw [row,show ∀ y : ℝ,(c+r/2*(x^2-y^2)-c)^2=
      (r/2)^2*x^4+(-2*(r/2)^2*x^2)*y^2+(r/2)^2*y^4 by intro; ring,poly]
    ring
  constructor
  · simp_rw [mean,poly]; ring
  · simp_rw [var,poly]; ring

end InformationTheory
