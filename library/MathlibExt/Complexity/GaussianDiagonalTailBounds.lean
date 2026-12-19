/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MeasureTheory Set Real

/-- **Equal-threshold Gaussian quadrant mass has a two-sided bound on the same scale.**
For fixed $0<r<1$, integrate the standard bivariate Gaussian density of correlation $r$
over $(t,\infty)^2$, writing its arguments as $(t+u,t+v)$ with positive excesses $u,v$.
For $t\ge1$ the mass lies between two positive multiples of $e^{-t^2/(1+r)}/t^2$.
The constants are explicit and depend only on $r$, not $t$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.24(b–d), pp. 274–275, which asks for a polylogarithmically
accurate small-mass exponent for equal Gaussian thresholds. The two-sided bound directly on the
integrated bivariate density, of order exp(−t²/(1+r))/t² at fixed correlation, is proved here.
The weighted integration-by-parts identity (9.17) is not claimed. -/
theorem gaussian_diagonal_tail_bounds (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    let V := 1-r^2
    let K := 1/(2*π*sqrt V)
    let ν := (volume : Measure ℝ).restrict (Ioi 0)
    let Q := fun t : ℝ => ∫ z : ℝ × ℝ,
      K*exp (-((t+z.1)^2-2*r*(t+z.1)*(t+z.2)+(t+z.2)^2)/(2*V)) ∂ν.prod ν
    let L := K*exp (-2/(1+r)-1/V)
    let U := K*(1+r)^2
    0 < L ∧ ∀ t ≥ (1:ℝ), L*exp (-t^2/(1+r))/t^2 ≤ Q t ∧ Q t ≤ U*exp (-t^2/(1+r))/t^2 := by
  intro V K ν Q L U
  have op : 0<1+r := by linarith [hr.1]
  have vp : 0<V := by dsimp [V]; nlinarith only [mul_pos (sub_pos.mpr hr.2) op]
  have kp : 0<K := by dsimp [K]; positivity
  refine ⟨mul_pos kp (exp_pos _),?_⟩; intro t ht; have tp : 0<t := by linarith
  let a := t/(1+r); have ap : 0<a := div_pos tp op
  let base := K*exp (-t^2/(1+r)); have bp : 0<base := mul_pos kp (exp_pos _)
  let W (u v : ℝ) := (u^2-2*r*u*v+v^2)/(2*V)
  let G (z : ℝ × ℝ) := base*(exp (-a*z.1)*exp (-a*z.2))*exp (-W z.1 z.2)
  let upper (z : ℝ × ℝ) := base*(exp (-a*z.1)*exp (-a*z.2))
  have form : Q t=∫ z,G z ∂ν.prod ν := by
    dsimp only [Q]; congr 1; funext z; dsimp only [G,base,W,a]; rw [mul_assoc K,← mul_assoc K]
    simp only [mul_assoc]; congr 1; simp_rw [← exp_add]; congr 1; have nz : 1-r^2≠0 := vp.ne'
    dsimp only [V]; field_simp [nz,op.ne']; ring
  have nn u v : 0≤W u v := by
    apply div_nonneg _ (by positivity)
    nlinarith only [sq_nonneg (u-r*v),mul_nonneg vp.le (sq_nonneg v)]
  have cmp z : G z≤upper z :=
    mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr (nn ..)))
  have int1 : Integrable (fun x : ℝ => exp (-a*x)) ν :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ap) 0
  have iU : Integrable upper (ν.prod ν) := (int1.mul_prod int1).const_mul base
  have iG : Integrable G (ν.prod ν) := iU.mono_nonneg (by dsimp [G,W]; fun_prop)
    (ae_of_all _ fun z => by dsimp [G]; positivity) (ae_of_all _ cmp)
  rw [form]; constructor
  · let I := Ioc (0:ℝ) (1/t); let rect := I ×ˢ I
    have mi : MeasurableSet I := measurableSet_Ioc; have mr : MeasurableSet rect := mi.prod mi
    have inner : ν.real I = 1/t := by
      dsimp [ν,Measure.real]
      rw [Measure.restrict_apply mi,inter_eq_left.mpr (fun y (hy : y∈I) => hy.1)]
      simp [I,Real.volume_Ioc,tp.le]
    have area : (ν.prod ν).real rect=(1/t)^2 := by simp [rect,inner,sq]
    let low := base*exp (-2/(1+r)-1/V)
    have point (z : ℝ × ℝ) (hz : z∈rect) : low≤G z := by
      obtain ⟨⟨up,ub⟩,⟨wp,wb⟩⟩ := hz
      have one : 1/t≤1 := (div_le_one tp).mpr ht
      have wu : W z.1 z.2≤1/V := by
        dsimp only [W]; apply (div_le_iff₀ (by positivity)).mpr
        rw [show (1/V)*(2*V)=2 by field_simp]
        nlinarith only [(sq_le_sq₀ up.le zero_le_one).mpr (ub.trans one),
          (sq_le_sq₀ wp.le zero_le_one).mpr (wb.trans one),
          mul_nonneg (mul_nonneg hr.1.le up.le) wp.le]
      have au := mul_le_mul_of_nonneg_left ub ap.le; have av := mul_le_mul_of_nonneg_left wb ap.le
      have eq : a*(1/t)=1/(1+r) := by dsimp [a]; field_simp
      rw [eq] at au av; dsimp only [G,low]; simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ bp.le
      rw [← exp_add,← exp_add]; apply exp_le_exp.mpr
      rw [show -2/(1+r) = -(1/(1+r)) - 1/(1+r) by ring]
      linarith only [au,av,wu]
    have finite : ν I ≠ ⊤ := by
      intro eq; have e := inner; rw [measureReal_def,eq,ENNReal.toReal_top] at e
      exact (one_div_pos.mpr tp).ne e
    have finrect : (ν.prod ν) rect ≠ ⊤ := by
      rw [show rect=I ×ˢ I from rfl,Measure.prod_prod]; exact ENNReal.mul_ne_top finite finite
    have h1 := setIntegral_mono_on (μ := ν.prod ν) (s := rect) (f := fun _ => low) (g := G)
      (integrableOn_const finrect)
      iG.integrableOn mr point
    have h2 := setIntegral_le_integral (s := rect) iG
      (ae_of_all _ fun z => by dsimp [G]; positivity)
    rw [setIntegral_const,smul_eq_mul,area] at h1
    apply le_trans _ (h1.trans h2); exact le_of_eq (by dsimp [low,L,base]; ring)
  · apply (integral_mono iG iU cmp).trans_eq; dsimp only [upper]
    rw [integral_const_mul,integral_prod_mul (f := fun x : ℝ => exp (-a*x))
      (g := fun y : ℝ => exp (-a*y))]
    have v : (∫ x,exp (-a*x) ∂ν)=1/a := by
      rw [show (∫ x,exp (-a*x) ∂ν)=_ from integral_exp_mul_Ioi (neg_lt_zero.mpr ap) 0]; simp
    rw [v]; dsimp only [a,base,U]; field_simp [op.ne',tp.ne']

end MathlibExt.Complexity
