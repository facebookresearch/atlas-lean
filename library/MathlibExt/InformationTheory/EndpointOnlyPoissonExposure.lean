/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real MeasureTheory Set

/-- **Effective exposure when a Poisson window retains only its first and last events.**
In a window of parameter $T \in \mathbb{R}$ (the Poisson model takes $T > 0$; the identities
also hold algebraically for all $T \in \mathbb{R}$, with `Icc 0 T` empty for $T < 0$), report
no event, one timestamp, or the two outer timestamps.
For a pair with span $s$, summing over all possible interior counts gives likelihood
density $r^2\exp(-r(T-s))$ at positive rate $r$. Empty and single-event windows instead
have likelihoods $\exp(-rT)$ and $r\exp(-rT)$, respectively. For a log likelihood of the
form $c\log r-er$, as obtained by adding log likelihoods for independent observation
windows of a homogeneous Poisson process with common rate $r$, the unique maximizer
at positive count and exposure is $c/e$. Expected effective exposure in one window is
$2(1-e^{-rT})/r-Te^{-rT}$, which times $r$ equals its expected retained count.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.12, p. 177 (Poisson count probabilities).
Proved here: endpoint-only likelihood, exposure reduction and its expected size.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem endpoint_only_poisson_exposure (r T : ℝ) (hr : 0 < r) :
    let q := exp (-r*T)
    let E := 2*(1-q)/r-T*q
    let C := (r*T)*q+2*(1-q-(r*T)*q)
    (∀ s∈Icc (0:ℝ) T,HasSum (fun j : ℕ => exp (-r*T)*r^2*(r*s)^j/j.factorial)
      (r^2*exp (-r*(T-s)))) ∧
      (T-(∫ x in (0:ℝ)..T,(1-exp (-r*x))*(1-exp (-r*(T-x)))))=E ∧ r*E=C ∧
        ∀ c e : ℝ,0<c → 0<e → let L := fun z : ℝ => c*log z-e*z
          (∀ z>0,L z≤L (c/e) ∧ (L z=L (c/e) ↔ z=c/e)) := by
  intro q E C
  have neg : (-r)≠0 := neg_ne_zero.mpr hr.ne'
  have integ : (∫ x in (0:ℝ)..T,exp (-r*x))=(1-q)/r := by
    have d x : HasDerivAt (fun y : ℝ => exp (-r*y)/(-r)) (exp (-r*x)) x := by
      convert (((hasDerivAt_id x).const_mul (-r)).exp).div_const (-r) using 1 <;> dsimp
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    dsimp only [q]; rw [mul_zero,exp_zero,div_neg,div_neg]; ring
  have mirror : (∫ x in (0:ℝ)..T,exp (-r*(T-x)))=(1-q)/r := by
    convert intervalIntegral.integral_comp_sub_left (fun y : ℝ => exp (-r*y)) T (a:=0) (b:=T)
      |>.trans ?_ using 1
    simpa using integ
  have cn : Continuous (fun x : ℝ => exp (-r*x)) := by fun_prop
  have cr : Continuous (fun x : ℝ => exp (-r*(T-x))) := by fun_prop
  refine ⟨?_,?_,?_,?_⟩
  · intro s _
    convert (NormedSpace.expSeries_div_hasSum_exp (r*s)).mul_left (exp (-r*T)*r^2) using 1
    · funext j; ring
    · rw [←Real.exp_eq_exp_ℝ,show exp (-r*T)*r^2*exp (r*s)=r^2*(exp (-r*T)*exp (r*s)) by ring,
        ←exp_add]; congr 2; ring
  · have eq x : (1-exp (-r*x))*(1-exp (-r*(T-x)))=(1+q)-exp (-r*x)-exp (-r*(T-x)) := by
      have common : exp (-r*x)*exp (-r*(T-x))=q := by rw [←exp_add]; congr 1; ring
      linear_combination common
    have left : Continuous (fun x : ℝ => (1+q)-exp (-r*x)) := continuous_const.sub cn
    simp_rw [eq]; rw [intervalIntegral.integral_sub (left.intervalIntegrable _ _)
      (cr.intervalIntegrable _ _),intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _)
      (cn.intervalIntegrable _ _),integ,mirror,intervalIntegral.integral_const]; simp [E]; ring
  · dsimp only [E,C]; field_simp; ring
  · intro c e cp ep L z zp; let m := c/e; have mp : 0<m := div_pos cp ep
    have identity : L z-L m=c*(log (z/m)-(z/m-1)) := by
      dsimp only [L]; rw [log_div zp.ne' mp.ne']; dsimp only [m]; field_simp; ring
    have nn := log_le_sub_one_of_pos (div_pos zp mp)
    have bound := mul_nonpos_of_nonneg_of_nonpos cp.le (sub_nonpos.mpr nn)
    refine ⟨sub_nonpos.mp (identity ▸ bound),⟨?_,?_⟩⟩
    · intro h; by_contra no; have ne : z/m≠1 := fun h => no ((div_eq_one_iff_eq mp.ne').mp h)
      have neg := mul_neg_of_pos_of_neg cp (sub_neg.mpr (log_lt_sub_one_of_pos (div_pos zp mp) ne))
      change L z=L m at h; rw [←identity,h,sub_self] at neg; exact lt_irrefl _ neg
    · rintro rfl; rfl

end InformationTheory
