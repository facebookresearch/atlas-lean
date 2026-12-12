/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace InformationTheory
open Real

/-- **A repeat surcharge can make a mixture of singles and pairs better for covariance estimation.**
Singles are centred Gaussian of variance $v>0$; each pair is jointly centred Gaussian with
both variances $v$ and correlation $0<r<1$. Take the information quadratic form $Q$ displayed
below as given. Subjects are independent. Use local coordinates log variance and
correlation. Spend fraction $t$ on pairs costing $c>0$ each and the rest on unit-cost single
readings. Equal total spending is understood in the continuous design. Write $a=c(1+r^2)$.
All spending should go to pairs when $a\le4$. For $a>4$ the unique determinant-maximizing
pair share is $a/[2(a-2)]$, strictly between one half and one. The boundary case $a=4$
still has a unique maximum.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.16, p. 667, poses covariance estimation from Gaussian data.
Proved here: the joint information determinant and optimal repeat-spending fraction.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem repeat_surcharge_covariance_design (r c : ℝ) (rr : r ∈ Set.Ioo (0 : ℝ) 1)
    (cp : 0 < c) :
    let Q := fun t x y : ℝ => ((1-t)*x^2+t/c*((x+y/(1+r))^2+(x-y/(1-r))^2))/2
    let D := fun t => Q t 1 0*Q t 0 1-((Q t 1 1-Q t 1 0-Q t 0 1)/2)^2
    let a := c*(1+r^2); let b := if a≤4 then 1 else a/(2*(a-2))
    let K := 2*c^2*(1-r^2)^2
    (∀ x y : ℝ,deriv (fun u => log (exp (x*u)*(1+r+y*u))) 0=x+y/(1+r) ∧
      deriv (fun u => log (exp (x*u)*(1-r-y*u))) 0=x-y/(1-r)) ∧
    (∀ t,K*D t=t*(a+(2-a)*t)) ∧ b∈Set.Ioc (1/2:ℝ) 1 ∧ (b=1 ↔ a≤4) ∧
      (∀ t∈Set.Icc (0:ℝ) 1,D t≤D b ∧ (D t=D b ↔ t=b)) ∧
        (a≤4 → ∀ t,K*(D 1-D t)=(1-t)*((4-a)+(a-2)*(1-t))) ∧
        (4<a → ∀ t,K*(D b-D t)=(a-2)*(t-b)^2) := by
  intro Q D a b K
  have rp := rr.1; have rm := sub_pos.mpr rr.2
  have one : 1-r^2=(1-r)*(1+r) := by ring
  have pos : 0<1-r^2 := one ▸ mul_pos rm (by positivity)
  have kp : 0<K := by dsimp only [K]; positivity
  have ap : 0<a := by dsimp only [a]; positivity
  have form t : K*D t=t*(a+(2-a)*t) := by
    dsimp only [K,D,Q,a]; rw [one]; field_simp [rm.ne']; ring
  have edge t : K*(D 1-D t)=(1-t)*((4-a)+(a-2)*(1-t)) := by rw [mul_sub,form,form]; ring
  have openform (big : 4<a) : b=a/(2*(a-2)) := ite_eq_right big.not_ge
  have gap (big : 4<a) t : K*(D b-D t)=(a-2)*(t-b)^2 := by
    rw [mul_sub,form,form,openform big]; have pp : 0<a-2 := by linarith only [big]
    field_simp; ring
  have ub (big : 4<a) : b<1 := by
    rw [openform big,div_lt_one (by linarith only [big])]; linarith only [big]
  have bi : b∈Set.Ioc (1/2:ℝ) 1 := by
    by_cases small : a≤4
    · rw [show b=1 from ite_eq_left small]; constructor <;> norm_num
    · have big := lt_of_not_ge small; have p : 0<a-2 := by linarith only [big]
      exact ⟨by rw [openform big,lt_div_iff₀ (by positivity)]; linarith,(ub big).le⟩
  have scores (x y : ℝ) : deriv (fun u => log (exp (x*u)*(1+r+y*u))) 0=x+y/(1+r) ∧
      deriv (fun u => log (exp (x*u)*(1-r-y*u))) 0=x-y/(1-r) := by
    have amp : HasDerivAt (fun u : ℝ => exp (x*u)) x 0 := by
      convert (((hasDerivAt_id (0:ℝ)).const_mul x).exp) using 1 <;> simp
    have tilt : HasDerivAt (fun u : ℝ => y*u) y 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_mul y)
    constructor
    · convert ((amp.mul (tilt.const_add (1+r))).log (by
        simp only [Pi.mul_apply, mul_zero, exp_zero, add_zero, one_mul, ne_eq]
        positivity)).deriv using 1
      simp; field_simp
    · convert ((amp.mul (tilt.const_sub (1-r))).log (by simp; linarith only [rm])).deriv using 1
      simp; field_simp [rm.ne']; ring
  refine ⟨scores,form,bi,⟨fun e => by by_contra! big; exact (ub big).ne e,
    fun small => ite_eq_left small⟩,
    ?_,fun _ => edge,gap⟩
  intro t ht; by_cases eq : t=b
  · rw [eq]; simp
  have strict : D t<D b := by
    apply sub_pos.mp; apply pos_of_mul_pos_right (a:=K) _ kp.le
    by_cases small : a≤4
    · have eb : b=1 := ite_eq_left small; rw [eb] at eq ⊢; rw [edge]
      have z := sub_pos.mpr (lt_of_le_of_ne ht.2 eq)
      apply mul_pos z; by_cases mid : 2≤a
      · rcases eq_or_lt_of_le small with e|l
        · rw [e]; linarith only [z]
        · nlinarith only [l,mul_nonneg (sub_nonneg.mpr mid) z.le]
      · have p := lt_of_not_ge mid; nlinarith only [mul_nonneg (sub_nonneg.mpr p.le) ht.1]
    · have big := lt_of_not_ge small; rw [gap big]
      exact mul_pos (by linarith only [big]) (sq_pos_of_ne_zero (sub_ne_zero.mpr eq))
  exact ⟨strict.le,iff_of_false strict.ne eq⟩

end InformationTheory
