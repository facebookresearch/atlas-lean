/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open MeasureTheory Real

/-- **Two disjoint-window covariances separate exponential persistence from readout variance.**
A stationary signal has covariance $a\exp(-r|t|)$, with positive amplitude and decay rate.
Integrate it over consecutive unit exposures. Mutually independent centered readout errors
of common variance $v$, jointly independent of the signal, add $v$ to each diagonal entry
only. The covariance with the next exposure is a squared attenuation
factor times $a$; leaving one extra exposure between them multiplies it by $e^{-r}$. Together
with the observed variance these readings identify all three parameters. In particular the
variance reading has a sharp lower bound for each pair $x,y$ of lag-one and lag-two
readings satisfying $0 < y < x$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.2, p. 660 (covariance in a linear dynamical system).
Proved here: the exposure integrals, parameter inverse, and feasibility of independent noise.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem adjacent_exposure_covariance_calibration (x y z : ℝ) (yp : 0 < y) (yx : y < x) :
    let off := fun a r d : ℝ => ∫ t in (0:ℝ)..1,∫ u in d..(d+1),a*exp (-r*(u-t))
    let diag := fun a r v : ℝ => v+2*(∫ t in (0:ℝ)..1,∫ u in (0:ℝ)..t,a*exp (-r*(t-u)))
    let R := log (x/y); let A := x*R^2/(1-y/x)^2
    let B := 2*A*(R-1+y/x)/R^2
    let fits := fun a r v : ℝ => 0<a ∧ 0<r ∧ 0≤v ∧ off a r 1=x ∧ off a r 2=y ∧ diag a r v=z
    (∀ a r v : ℝ,0<r → off a r 1=a*((1-exp (-r))/r)^2 ∧ off a r 2=exp (-r)*off a r 1 ∧
      diag a r v=v+2*a*(r-1+exp (-r))/r^2) ∧
      (∀ a r v,fits a r v ↔ B≤z ∧ a=A ∧ r=R ∧ v=z-B) := by
  intro off diag R A B fits
  have expI (r l h : ℝ) (rn : r≠0) : (∫ t in l..h,exp (r*t))=(exp (r*h)-exp (r*l))/r := by
    rw [intervalIntegral.integral_comp_mul_left exp rn,integral_exp]; simp; ring
  have law (a r v : ℝ) (rp : 0<r) : off a r 1=a*((1-exp (-r))/r)^2 ∧
      off a r 2=exp (-r)*off a r 1 ∧ diag a r v=v+2*a*(r-1+exp (-r))/r^2 := by
    have n := rp.ne'; have m := neg_ne_zero.mpr n
    have row t u : a*exp (-r*(u-t))=(a*exp (r*t))*exp (-r*u) := by
      rw [mul_assoc,←exp_add]; congr 2; ring
    have offI d : off a r d=(a*((exp (-r*(d+1))-exp (-r*d))/(-r)))*((exp r-1)/r) := by
      dsimp only [off]; simp_rw [row,intervalIntegral.integral_const_mul,expI _ _ _ m]
      rw [show (fun t : ℝ => a*exp (r*t)*((exp (-r*(d+1))-exp (-r*d))/(-r)))=
        (fun t => (a*((exp (-r*(d+1))-exp (-r*d))/(-r)))*exp (r*t)) by funext t; ring,
        intervalIntegral.integral_const_mul,expI _ _ _ n]; simp
    have dbl : exp (-r*2)=exp (-r)^2 := by rw [mul_two,exp_add]; ring
    have tri : exp (-r*3)=exp (-r)^3 := by rw [show -r*3=(-r*2)+ -r by ring,exp_add,dbl]; ring
    have e₁ : off a r 1=a*((1-exp (-r))/r)^2 := by
      rw [offI]; norm_num; rw [←neg_mul,dbl,exp_neg]; field_simp; ring
    have e₂ : off a r 2=exp (-r)*off a r 1 := by
      rw [offI,e₁]; norm_num; rw [←neg_mul,←neg_mul,tri,dbl,exp_neg]; field_simp; ring
    have inner t : (∫ u in (0:ℝ)..t,a*exp (-r*(t-u)))=a/r*(1-exp (-r*t)) := by
      simp_rw [show ∀ u : ℝ,a*exp (-r*(t-u))=(a*exp (-r*t))*exp (r*u) by
        intro u; rw [mul_assoc,←exp_add]; congr 2; ring,
        intervalIntegral.integral_const_mul,expI _ _ _ n]
      rw [mul_zero,exp_zero,neg_mul,exp_neg]; field_simp
    refine ⟨e₁,e₂,?_⟩; dsimp only [diag]; simp_rw [inner]; rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (by apply Continuous.intervalIntegrable; fun_prop),expI _ _ _ m,
        intervalIntegral.integral_const]
    simp; field_simp; ring
  refine ⟨law,?_⟩; intro a r v
  have xp := yp.trans yx; have rx : 0<R := log_pos ((one_lt_div yp).mpr yx)
  have unit : 0<1-y/x := sub_pos.mpr ((div_lt_one xp).mpr yx)
  have er : exp (-R)=y/x := by dsimp only [R]; rw [exp_neg,exp_log (div_pos xp yp)]; field_simp
  constructor
  · rintro ⟨ap,rp,vp,ex,ey,ez⟩; obtain ⟨o,t,d⟩ := law a r v rp
    have rate : exp (-r)=y/x := (eq_div_iff xp.ne').mpr (by rw [←ex,←ey,t])
    have same : r=R := by linarith only [exp_injective (rate.trans er.symm)]
    subst r; rw [er] at o d
    have amp : a=A := by
      dsimp only [A]; rw [ex] at o; field_simp at o ⊢; linarith only [o]
    subst a; rw [d] at ez; change v+B=z at ez
    exact ⟨by linarith, rfl,rfl,by linarith⟩
  · rintro ⟨lo,rfl,rfl,rfl⟩; obtain ⟨o,t,d⟩ := law A R (z-B) rx
    have one : off A R 1=x := by rw [o,er]; dsimp only [A]; field_simp
    refine ⟨by dsimp only [A]; positivity,rx,sub_nonneg.mpr lo,one,?_,?_⟩
    · rw [t,er,one]; field_simp
    · rw [d,er]; dsimp only [B]; ring

end InformationTheory
