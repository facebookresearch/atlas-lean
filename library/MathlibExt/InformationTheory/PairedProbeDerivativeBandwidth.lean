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
open Set MeasureTheory Real

/-- **The unique minimax pair of secant probes for a derivative under bounded slope drift.**
Probe to the left and right of zero at distances $l,r>0$. The secant averages the local slope,
whose deviation from the target slope is bounded by $h|t|$; the additive noise in the measured
difference has mean zero and standard deviation $s>0$; take $h>0$ and a continuous slope
deviation. The worst bias magnitude is $h(l^2+r^2)/(2(l+r))$, attained by a V-shaped slope.
Jointly optimizing both probes gives $l=r=\sqrt{s/h}$ and
worst squared risk $hs/2$. An asymmetric pair is strictly worse even at the best bandwidth.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (linear estimation under additive noise).
Proved here: sharp secant bias, least favorable slope, and the optimal two-sided design.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem paired_probe_derivative_bandwidth (h s : ℝ) (hp : 0 < h) (sp : 0 < s) :
    let sec := fun (l r : ℝ) (f : ℝ → ℝ) => (∫ t in -l..r,f t)/(l+r)
    let B := fun l r : ℝ => h*(l^2+r^2)/(2*(l+r))
    let R := fun l r : ℝ => (s/(l+r))^2+(B l r)^2
    let d := sqrt (s/h)
    (∀ l>0,∀ r>0,(∀ f : ℝ → ℝ,Continuous f → (∀ t∈Icc (-l) r,|f t|≤h*|t|) →
      |sec l r f|≤B l r) ∧ sec l r (fun t => h*|t|)=B l r) ∧
      R d d=h*s/2 ∧ ∀ l>0,∀ r>0,R d d≤R l r ∧ (R d d=R l r ↔ l=d ∧ r=d) := by
  intro sec B R d
  have exactB l (lp : 0<l) r (rp : 0<r) : sec l r (fun t => h*|t|)=B l r := by
    dsimp only [sec,B]
    rw [←intervalIntegral.integral_add_adjacent_intervals (b:=(0:ℝ))
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    have left : (∫ t in -l..0,h*|t|)=∫ t in -l..0,(-h)*t := by
      apply intervalIntegral.integral_congr; intro t ht; rw [uIcc_of_le (by linarith : -l≤0)] at ht
      dsimp only; rw [abs_of_nonpos ht.2]; ring
    have right : (∫ t in (0:ℝ)..r,h*|t|)=∫ t in (0:ℝ)..r,h*t := by
      apply intervalIntegral.integral_congr; intro t ht; rw [uIcc_of_le rp.le] at ht
      dsimp only; rw [abs_of_nonneg ht.1]
    rw [left,right,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      integral_id,integral_id]
    field_simp [(add_pos lp rp).ne']; ring
  have dp : 0<d := sqrt_pos.mpr (div_pos sp hp); have dd : d^2=s/h := sq_sqrt (div_pos sp hp).le
  have ds : h*d^2=s := by rw [dd]; field_simp
  have optimum : R d d=h*s/2 := by dsimp only [R,B]; rw [←ds]; field_simp; ring
  refine ⟨?_,optimum,?_⟩
  · intro l lp r rp; refine ⟨?_,exactB l lp r rp⟩; intro f cf bd
    rw [←exactB l lp r rp]; dsimp only [sec]; rw [abs_div,abs_of_pos (add_pos lp rp)]
    apply div_le_div_of_nonneg_right _ (add_pos lp rp).le; rw [abs_le]
    have order : -l≤r := by linarith
    constructor
    · rw [←intervalIntegral.integral_neg]; apply intervalIntegral.integral_mono_on order
        (by apply Continuous.intervalIntegrable; fun_prop) (cf.intervalIntegrable _ _)
      intro t ht; exact (abs_le.mp (bd t ht)).1
    · apply intervalIntegral.integral_mono_on order (cf.intervalIntegrable _ _)
        (by apply Continuous.intervalIntegrable; fun_prop)
      intro t ht; exact (abs_le.mp (bd t ht)).2
  · intro l lp r rp; let n := l+r; have np : 0<n := add_pos lp rp
    have diff : B l r-h*n/4=h*(l-r)^2/(4*n) := by dsimp only [B,n]; field_simp; ring
    have nn : 0≤B l r-h*n/4 := diff ▸ div_nonneg (mul_nonneg hp.le (sq_nonneg _)) (by positivity)
    have bp : 0<B l r := by dsimp only [B]; positivity
    have bound : R l r-h*s/2=(s/n-h*n/4)^2+(B l r-h*n/4)*(B l r+h*n/4) := by
      dsimp only [R]; change (s/n)^2+(B l r)^2-h*s/2=_; field_simp; ring
    have pp : 0<B l r+h*n/4 := by positivity
    have q := mul_nonneg nn pp.le
    refine ⟨by rw [optimum]; linarith only [bound,q,sq_nonneg (s/n-h*n/4)],⟨?_,?_⟩⟩
    · intro e; rw [optimum] at e; rw [←e,sub_self] at bound
      have z : (B l r-h*n/4)*(B l r+h*n/4)=0 := by linarith only [bound,q,sq_nonneg (s/n-h*n/4)]
      have lr : l=r := by
        have h0 := (mul_eq_zero.mp z).resolve_right pp.ne'; rw [h0] at diff
        have z' := (div_eq_zero_iff.mp diff.symm).resolve_right (by positivity)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z').resolve_left hp.ne'))
      have eq := sub_eq_zero.mp (sq_eq_zero_iff.mp
        (show (s/n-h*n/4)^2=0 by linarith only [bound,z]))
      dsimp only [n] at eq; rw [lr] at eq; field_simp at eq
      have same := (sq_eq_sq₀ rp.le dp.le).mp
        ((mul_right_inj' hp.ne').mp (by nlinarith only [eq,ds]))
      exact ⟨lr.trans same,same⟩
    · rintro ⟨rfl,rfl⟩; rfl

end InformationTheory
