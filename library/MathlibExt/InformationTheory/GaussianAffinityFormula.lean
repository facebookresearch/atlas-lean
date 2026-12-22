/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace InformationTheory

open Real MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Hellinger affinity of two scalar Gaussian laws.**
Let $p,q$ be Gaussian densities with means $a,b$ and positive variances $v,w$. Their affinity
$B=\int\sqrt{pq}$ is $\sqrt{2\sqrt{vw}/(v+w)}\exp(-(a-b)^2/(4(v+w)))$, and the squared
Hellinger distance in the convention $\int(\sqrt p-\sqrt q)^2$ is $2-2B$. In fact the
normalized density $\sqrt{pq}/B$ is Gaussian with mean $(aw+bv)/(v+w)$ and variance
$2vw/(v+w)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.7, (7.41) and the covariance formula following it, p. 134, gives the
squared Hellinger distance; (7.5), p. 117, relates it to affinity. This formalization also
proves the pointwise Gaussian factorization of the geometric mean of the two scalar densities.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem gaussian_affinity_formula (a b : ℝ) (v w : ℝ≥0) (hv : 0 < v) (hw : 0 < w) :
    let p := gaussianPDFReal a v
    let q := gaussianPDFReal b w
    let M := (a*w+b*v)/(v+w)
    let U : ℝ≥0 := 2*v*w/(v+w)
    let B := √(2*√((v:ℝ)*w)/(v+w))*exp (-(a-b)^2/(4*(v+w)))
    (∀ x, √(p x*q x) = B*gaussianPDFReal M U x) ∧ (∫ x, √(p x*q x)) = B ∧
      (∫ x, (√(p x)-√(q x))^2) = 2-2*B := by
  intro p q M U B
  have v0 : 0 < (v:ℝ) := hv; have w0 : 0 < (w:ℝ) := hw
  have s0 : 0 < (v:ℝ)+w := add_pos v0 w0
  have u0 : 0 < U := by dsimp only [U]; positivity
  have uc : (U:ℝ) = 2*(v:ℝ)*w/(v+w) := by dsimp [U]
  have norm : (√(2*π*v)*√(2*π*w))⁻¹ = (2*√((v:ℝ)*w)/(v+w))/(2*π*U) := by
    have e : √(2*π*v)*√(2*π*w) = 2*π*√((v:ℝ)*w) := by
      rw [← sqrt_mul (by positivity),show 2*π*(v:ℝ)*(2*π*w)=(2*π)^2*((v:ℝ)*w) by ring,
        sqrt_mul (sq_nonneg _),sqrt_sq (by positivity : 0 ≤ 2*π)]
    rw [e,uc]; field_simp [s0.ne',v0.ne',w0.ne',pi_pos.ne',(sqrt_pos_of_pos (mul_pos v0 w0)).ne']
    rw [sq_sqrt (mul_pos v0 w0).le]
  have row x : √(p x*q x) = B*gaussianPDFReal M U x := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg (by dsimp [B]; positivity)
      (gaussianPDFReal_nonneg ..))).mp
    rw [sq_sqrt (mul_nonneg (gaussianPDFReal_nonneg ..) (gaussianPDFReal_nonneg ..))]
    have bb : 0 ≤ 2*√((v:ℝ)*w)/(v+w) := by positivity
    simp only [B,gaussianPDFReal_def,mul_pow,sq_sqrt bb,inv_pow,
      sq_sqrt (by positivity : 0 ≤ 2*π*(U:ℝ))]
    have expn : -(x-a)^2/(2*v) + -(x-b)^2/(2*w) =
        (-(a-b)^2/(4*(v+w)))*2 + (-(x-M)^2/(2*U))*2 := by rw [uc]; dsimp [M]; field_simp; ring
    calc _ = (√(2*π*v)*√(2*π*w))⁻¹*exp (-(x-a)^2/(2*v)+ -(x-b)^2/(2*w)) := by
           rw [exp_add,mul_inv_rev]; ring
         _ = _ := by rw [norm,expn,exp_add]; simp only [mul_two,exp_add]; ring
  have affinity : (∫ x, √(p x*q x)) = B := by
    simp_rw [row]; rw [integral_const_mul,integral_gaussianPDFReal_eq_one _ u0.ne',mul_one]
  have rootInt : Integrable (fun x => √(p x*q x)) :=
    (integrable_gaussianPDFReal _ _).const_mul B
      |>.congr (ae_of_all _ fun x => (row x).symm)
  have sub x : (√(p x)-√(q x))^2 = (p x+q x)-2*√(p x*q x) := by
    rw [sqrt_mul (gaussianPDFReal_nonneg ..)]
    nlinarith [sq_sqrt (gaussianPDFReal_nonneg a v x),sq_sqrt (gaussianPDFReal_nonneg b w x)]
  refine ⟨row,affinity,?_⟩; simp_rw [sub]
  have ip : Integrable p := integrable_gaussianPDFReal _ _
  have iq : Integrable q := integrable_gaussianPDFReal _ _
  have sum : Integrable (fun x => p x+q x) := ip.add iq
  rw [integral_sub sum (rootInt.const_mul 2),integral_add ip iq,integral_const_mul,affinity,
    show (∫ x, p x) = 1 from integral_gaussianPDFReal_eq_one _ hv.ne',
    show (∫ x, q x) = 1 from integral_gaussianPDFReal_eq_one _ hw.ne']; ring

end InformationTheory
