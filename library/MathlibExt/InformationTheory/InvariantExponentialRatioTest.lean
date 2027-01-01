/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Real Set MeasureTheory

/-- **A scale-free two-clock test has an exact ROC and a unique best gap threshold.** Two
independent exponential times have respective rates $r\lambda,\lambda$. For $t\ge0$, the test
accepts the higher-rate alternative when the first time is at most $t$ times the second. Its
probability is $rt/(1+rt)$, regardless of the unknown positive scale $\lambda$. For $r>1$ and null
ratio one, the largest power minus size among these thresholds is $(\sqrt r-1)/(\sqrt r+1)$,
uniquely at $t=1/\sqrt r$. For every size $s<1$ the threshold $s/(1-s)$ attains power $rs/(1-s+rs)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330 (testing exponential rates).
Proved here: the two-clock ratio curve and its maximum vertical separation.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem invariant_exponential_ratio_test (r : ℝ) (hr : 1 < r) :
    let F := fun (u rate t : ℝ) => ∫ y : ℝ in Ioi 0, rate*exp (-rate*y)*(1-exp (-(u*rate*t)*y))
    let g := fun (rate t : ℝ) => F r rate t-F 1 rate t
    let c := sqrt r
    (∀ u rate t : ℝ, 0<u → 0<rate → 0≤t → F u rate t=u*t/(1+u*t)) ∧
      (∀ rate : ℝ, 0<rate → ∀ s ∈ Ico (0:ℝ) 1,
        F 1 rate (s/(1-s))=s ∧ F r rate (s/(1-s))=r*s/(1-s+r*s)) ∧
      ∀ rate : ℝ,0<rate → IsGreatest {x | ∃ t≥0,g rate t=x} ((c-1)/(c+1)) ∧
        ∀ t≥0,g rate t=(c-1)/(c+1) ↔ t=1/c := by
  intro F g c
  have prob u l t (up : 0<u) (lp : 0<l) (tn : 0≤t) : F u l t=u*t/(1+u*t) := by
    have pos : 0<l+u*l*t := add_pos_of_pos_of_nonneg lp (mul_nonneg (mul_pos up lp).le tn)
    have pt y : l*exp (-l*y)*(1-exp (-(u*l*t)*y))=l*exp (-l*y)-l*exp (-(l+u*l*t)*y) := by
      rw [mul_sub,mul_one,mul_assoc,←exp_add]; congr 2; ring
    dsimp only [F]; simp_rw [pt]
    rw [integral_sub ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr lp) 0).const_mul l)
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr pos) 0).const_mul l),
      integral_const_mul,integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr lp),integral_exp_mul_Ioi (neg_lt_zero.mpr pos)]
    simp only [mul_zero,exp_zero,neg_div,div_neg,neg_neg]
    field_simp [lp.ne',pos.ne',(show 0<1+u*t by positivity).ne']; ring
  have rp := zero_lt_one.trans hr; have cp : 0<c := sqrt_pos.mpr rp
  have sq : c^2=r := sq_sqrt rp.le
  have big : 1<c := by nlinarith only [sq,cp,hr]
  refine ⟨prob,?_,?_⟩
  · intro l lp s hs; have den := sub_pos.mpr hs.2; have t := div_nonneg hs.1 den.le
    rw [prob _ _ _ one_pos lp t,prob _ _ _ rp lp t]; constructor <;>
      field_simp [den.ne',(add_pos_of_pos_of_nonneg den (mul_nonneg rp.le hs.1)).ne']; ring
  · intro l lp
    have eq t (tn : 0≤t) : ((c-1)/(c+1)-g l t)*((c+1)*(1+r*t)*(1+t))=(c-1)*(c*t-1)^2 := by
      dsimp only [g]; rw [prob _ _ _ rp lp tn,prob _ _ _ one_pos lp tn]; simp only [one_mul]
      rw [←sq]; field_simp [(show 0<c+1 by positivity).ne',(show 0<1+c^2*t by positivity).ne',
        (show 0<1+t by positivity).ne']; ring
    have facts t (tn : 0≤t) : g l t≤(c-1)/(c+1) ∧ (g l t=(c-1)/(c+1) ↔ t=1/c) := by
      have dp : 0<(c+1)*(1+r*t)*(1+t) := by positivity
      have lb : 0≤(c-1)/(c+1)-g l t := by
        apply nonneg_of_mul_nonneg_left _ dp; rw [eq _ tn]
        exact mul_nonneg (sub_pos.mpr big).le (sq_nonneg _)
      refine ⟨sub_nonneg.mp lb,⟨?_,?_⟩⟩
      · intro tie; have e := eq t tn; rw [tie,sub_self,zero_mul] at e
        have z := sq_eq_zero_iff.mp ((mul_eq_zero.mp e.symm).resolve_left (sub_pos.mpr big).ne')
        apply (eq_div_iff cp.ne').mpr; linarith only [z]
      · rintro rfl; have e := eq (1/c) tn
        rw [show c*(1/c)-1=0 by field_simp; ring,zero_pow (by decide : 2≠0),mul_zero] at e
        exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right dp.ne')).symm
    exact ⟨⟨⟨1/c,by positivity,(facts _ (by positivity)).2.mpr rfl⟩,
      fun _ ⟨t,ht,h⟩ => h ▸ (facts t ht).1⟩,
      fun t ht => (facts t ht).2⟩

end InformationTheory
