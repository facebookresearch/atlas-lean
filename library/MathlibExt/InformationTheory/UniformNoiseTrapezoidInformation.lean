/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

namespace InformationTheory
open Real Set MeasureTheory

private theorem unitRamp : (∫ x in (0:ℝ)..1,negMulLog x)=1/4 := by
  let F := fun x : ℝ => x*negMulLog x/2+x^2/4
  have der x (hx : x∈Ioo (0:ℝ) 1) : HasDerivAt F (negMulLog x) x := by
    have z := (((hasDerivAt_id x).mul (hasDerivAt_negMulLog hx.1.ne')).div_const 2).add
      (((hasDerivAt_id x).pow 2).div_const 4)
    convert z using 1
    · rfl
    · dsimp [negMulLog_def]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ)≤1)
    (show ContinuousOn F _ by dsimp only [F]; fun_prop) der
    (continuous_negMulLog.intervalIntegrable 0 1)]
  norm_num [F]

/-- **Information through additive uniform noise at every width ratio.**
An input uniform on an interval of length $L$ is added to independent uniform noise on
an interval of length $d$. Put $a=\min(L,d)$ and $b=\max(L,d)$. On the support of the sum,
the density rises linearly to $1/b$, stays there for length $b-a$, then falls linearly.
Its differential entropy in nats is $\log b+a/(2b)$. Subtracting the noise entropy gives
the mutual information $L/(2d)$ for $L\le d$, and $\log(L/d)+d/(2L)$ for $L>d$.
The formula includes equal widths, when the plateau disappears.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Definition 2.6, p. 27 (differential entropy), and p. 29 (additive noise).
Proved here: the trapezoidal output entropy and its two exact information regimes.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem uniform_noise_trapezoid_information (L d : ℝ) (hL : 0 < L) (hd : 0 < d) :
    let a := min L d; let b := max L d
    let f := fun x : ℝ => min (min x a) (a+b-x)/(a*b)
    let H := ∫ x in (0:ℝ)..(a+b),negMulLog (f x)
    (∀ x∈Icc (0:ℝ) (L+d),min x L-max 0 (x-d)=min (min x a) (a+b-x)) ∧
    H=log b+a/(2*b) ∧ H-log d=if L≤d then L/(2*d) else log (L/d)+d/(2*L) := by
  intro a b f H
  have ap : 0<a := lt_min hL hd; have bp : 0<b := hL.trans_le (le_max_left _ _)
  have ab : a≤b := (min_le_left _ _).trans (le_max_left _ _)
  let g := fun x : ℝ => negMulLog (x/(a*b))
  have ramp : (∫ x in (0:ℝ)..a,g x)=a*(1/(4*b)+negMulLog (1/b)/2) := by
    have eq x : g x=(1/b)*negMulLog (x/a)+negMulLog (1/b)*(x/a) := by
      dsimp only [g]; rw [show x/(a*b)=(x/a)*(1/b) by ring,negMulLog_mul]; ring
    simp_rw [eq]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div negMulLog ap.ne']
    rw [intervalIntegral.integral_div,integral_id]; simp [ap.ne',unitRamp]; field_simp
  have cn : Continuous (fun x => negMulLog (f x)) := by dsimp [f]; fun_prop
  have left : (∫ x in (0:ℝ)..a,negMulLog (f x))=∫ x in (0:ℝ)..a,g x := by
    apply intervalIntegral.integral_congr; intro x hx; rw [uIcc_of_le ap.le] at hx
    dsimp only [f,g]; rw [min_eq_left hx.2,min_eq_left (by linarith only [hx.2,ab])]
  have middle : (∫ x in a..b,negMulLog (f x))=(b-a)*negMulLog (1/b) := by
    rw [intervalIntegral.integral_congr (g:=fun _ => negMulLog (1/b)) ?_,
      intervalIntegral.integral_const,smul_eq_mul]
    intro x hx; rw [uIcc_of_le ab] at hx; dsimp only [f]
    rw [min_eq_right hx.1,min_eq_left (by linarith only [hx.2])]; congr 1; field_simp
  have right : (∫ x in b..(a+b),negMulLog (f x))=∫ x in (0:ℝ)..a,g x := by
    rw [intervalIntegral.integral_congr (g:=fun x => g (a+b-x)) ?_,
      intervalIntegral.integral_comp_sub_left]
    · simp
    · intro x hx; rw [uIcc_of_le (by linarith only [ap])] at hx; dsimp only [f,g]
      rw [min_eq_right (ab.trans hx.1),min_eq_right (by linarith only [hx.1])]
  have eq : H=log b+a/(2*b) := by
    dsimp only [H]
    rw [←intervalIntegral.integral_add_adjacent_intervals (cn.intervalIntegrable 0 b)
      (cn.intervalIntegrable b (a+b)),←intervalIntegral.integral_add_adjacent_intervals
      (cn.intervalIntegrable 0 a) (cn.intervalIntegrable a b),left,middle,right,ramp]
    rw [negMulLog_def]; simp; field_simp; ring
  have overlap x (hx : x∈Icc (0:ℝ) (L+d)) : min x L-max 0 (x-d)=min (min x a) (a+b-x) := by
    dsimp only [a,b]; rcases le_total L d with h|h
    · rw [min_eq_left h,max_eq_right h]
      simp only [min_def,max_def]; split_ifs <;> linarith [hx.1,hx.2]
    · rw [min_eq_right h,max_eq_left h]
      simp only [min_def,max_def]; split_ifs <;> linarith [hx.1,hx.2]
  refine ⟨overlap,eq,?_⟩; rw [eq]; dsimp only [a,b]; by_cases o : L≤d
  · simp [o]
  · simp [o,min_eq_right (le_of_not_ge o),max_eq_left (le_of_not_ge o),log_div hL.ne' hd.ne']; ring

end InformationTheory
