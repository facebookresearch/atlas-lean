/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Metric Set Filter MeasureTheory ProbabilityTheory MetaMathlibExt
open scoped Topology

/-- **Gaussian ball mass has a radial slope with a unique peak in dimension at least two.**
In dimension $k+1$, let $F(r)$ be the standard Gaussian measure of the open Euclidean ball of
radius $r$ centred at the origin, and write $v$ for the volume of the unit ball. Set
$C=(k+1)v(\sqrt{2\pi})^{-(k+1)}$; then $C=(k+1)/\big((\sqrt 2)^{k+1}\,\Gamma((k+1)/2+1)\big)$.
At every radius $r>0$, $F$ has derivative $C r^k e^{-r^2/2}$. For $k>0$ this derivative attains
its unique maximum over positive radii at $\sqrt k$. For $k=0$ it decreases strictly on positive
radii.

Sources: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.17(a–b), (11.46), p. 372: the exercise gives (11.46) as the
Gaussian surface area of the centred ball $B_r$ of radius $r$ in dimension $n=k+1$ and states that
it is maximized at $r=\sqrt{n-1}$ (as $r\to 0^+$ when $n=1$). By the last sentence of
Definition 11.48 (p. 345) and the definition (11.13) of Gaussian Minkowski content (p. 344),
this surface area is the $\liminf$ of $(\gamma(B_{r+\epsilon/2})-\gamma(B_{r-\epsilon/2}))/\epsilon$
as $\epsilon\to0^+$, the symmetric difference quotient of the Gaussian measure of $B_r$.
Example 11.50 (p. 345) attributes the formula to K. Ball, "The reverse isoperimetric problem for
Gaussian measure", *Discrete Comput. Geom.* 10 (1993), p. 412, which gives it as
$n v_n r^{n-1}e^{-r^2/2}/(\sqrt{2\pi})^n$ and its maximum at $r=\sqrt{n-1}$
(not read; unverified). The theorem computes the derivative directly and does not formalize
Definition 11.48. -/
theorem gaussian_ball_radial_slope (k : ℕ) :
    let E := EuclideanSpace ℝ (Fin (k+1))
    let F := fun r : ℝ => (stdGaussian E).real (ball 0 r)
    let C := (k+1:ℝ) * (volume : Measure E).real (ball 0 1) / (sqrt (2*π))^(k+1)
    C = (k+1:ℝ) / ((sqrt 2)^(k+1) * Gamma ((k+1:ℝ)/2+1)) ∧
    (∀ r > 0, HasDerivAt F (C * r^k * exp (-r^2/2)) r) ∧
      (k = 0 → StrictAntiOn (deriv F) (Ioi 0)) ∧
        (0 < k → ∀ r > 0, r ≠ sqrt k → deriv F r < deriv F (sqrt k)) := by
  intro E F C
  let g (t : ℝ) := t^k*exp (-t^2/2)
  have cont : Continuous g := by dsimp [g]; fun_prop
  have pos : 0<C := by
    have h : 0 < (volume : Measure E).real (ball 0 1) := ENNReal.toReal_pos
      (measure_ball_pos volume _ (by norm_num : (0:ℝ)<1)).ne' (by finiteness)
    dsimp only [C]; positivity
  have mass {r : ℝ} (hr : 0<r) : F r=C*∫ t in (0:ℝ)..r,g t := by
    let K := ((sqrt (2*π))^(k+1))⁻¹
    have Kval : K=((sqrt (2*π))^(k+1))⁻¹ := rfl
    let weight (t : ℝ) := if t<r then K*exp (-t^2/2) else 0
    have m : F r = ∫ x : E, weight ‖x‖ := by
      dsimp only [F]; rw [← integral_indicator_one measurableSet_ball,stdGaussian_eq_withDensity,
        integral_withDensity_eq_integral_toReal_smul
          (measurable_stdGaussianPDFReal.ennreal_ofReal) (by simp)]
      apply integral_congr_ae; apply ae_of_all; intro x
      change (ENNReal.ofReal (stdGaussianPDFReal x)).toReal • (ball 0 r).indicator 1 x = _
      rw [ENNReal.toReal_ofReal (stdGaussianPDFReal_nonneg x)]
      by_cases h : ‖x‖<r <;>
        simp [Set.indicator,Metric.mem_ball,dist_zero_right,h,weight,stdGaussianPDFReal,Kval,E]
    rw [m,integral_fun_norm_addHaar]; simp only [E,finrank_euclideanSpace_fin,Nat.add_sub_cancel,
      smul_eq_mul,nsmul_eq_mul,Nat.cast_add_one]
    have int : (∫ t in Ioi (0:ℝ),t^k*weight t) = K*∫ t in (0:ℝ)..r,g t := by
      have e : (fun t : ℝ => t^k*weight t)=(Iio r).indicator (fun t => K*g t) := by
        funext t; by_cases h : t<r <;> simp [weight,indicator,h,g]; ring
      rw [e,setIntegral_indicator measurableSet_Iio,show Ioi (0:ℝ) ∩ Iio r=Ioo 0 r from rfl,
        integral_const_mul,intervalIntegral.integral_of_le hr.le,integral_Ioc_eq_integral_Ioo]
    rw [int]; dsimp only [C]; rw [Kval]; ring
  have d {r : ℝ} (hr : 0<r) : HasDerivAt F (C*g r) r := by
    have I := intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ)) (b := r)
      (cont.intervalIntegrable ..)
      cont.stronglyMeasurable.stronglyMeasurableAtFilter cont.continuousAt
    apply (I.const_mul C).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with t ht using mass ht
  have slope {r : ℝ} (hr : 0<r) : deriv F r=C*g r := (d hr).deriv
  have normalized : C = (k+1:ℝ)/((sqrt 2)^(k+1)*Gamma ((k+1:ℝ)/2+1)) := by
    dsimp only [C,E,Measure.real]; rw [EuclideanSpace.volume_ball]
    simp only [ENNReal.ofReal_one,one_pow,one_mul,Fintype.card_fin,Nat.cast_add_one]
    rw [ENNReal.toReal_ofReal (by positivity),sqrt_mul (by norm_num : (0:ℝ)≤2),mul_pow]
    field_simp
  refine ⟨normalized,fun r hr => by simpa [g,mul_assoc] using d hr,?_,?_⟩
  · rintro rfl x hx y hy lt; rw [slope hx,slope hy]; apply mul_lt_mul_of_pos_left _ pos
    simp only [g,pow_zero,one_mul]; apply exp_lt_exp.mpr
    nlinarith only [sq_lt_sq₀ hx.le hy.le |>.mpr lt]
  · intro hk r hr ne; have zp : 0<sqrt (k:ℝ) := by positivity
    have zz := sq_sqrt (Nat.cast_nonneg k : 0≤(k:ℝ)); rw [slope hr,slope zp]
    apply mul_lt_mul_of_pos_left _ pos
    have dg {t : ℝ} (ht : 0<t) : deriv g t = (k-t^2)*t^(k-1)*exp (-t^2/2) := by
      have h := (hasDerivAt_pow k t).mul (((hasDerivAt_pow 2 t).neg.div_const 2).exp)
      simp only [Pi.mul_def,Pi.neg_apply] at h; dsimp only [g]; rw [h.deriv]
      have e : t^k = t^(k-1)*t := by rw [← pow_succ,Nat.sub_one_add_one_eq_of_pos hk]
      rw [e]; norm_num; ring
    rcases lt_or_gt_of_ne ne with h|h
    · apply strictMonoOn_of_deriv_pos (convex_Icc r _) cont.continuousOn (fun x hx => ?_)
        (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
      rw [interior_Icc] at hx; have xp := hr.trans hx.1; rw [dg xp]
      have lt : 0 < (k:ℝ)-x^2 := by nlinarith only [(sq_lt_sq₀ xp.le zp.le).mpr hx.2,zz]
      exact mul_pos (mul_pos lt (pow_pos xp _)) (exp_pos _)
    · apply strictAntiOn_of_deriv_neg (convex_Icc _ r) cont.continuousOn (fun x hx => ?_)
        (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
      rw [interior_Icc] at hx; have xp := zp.trans hx.1; rw [dg xp]
      have lt : (k:ℝ)-x^2 < 0 := by nlinarith only [(sq_lt_sq₀ zp.le xp.le).mpr hx.1,zz]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos lt (pow_pos xp _)) (exp_pos _)

end MathlibExt.Complexity
