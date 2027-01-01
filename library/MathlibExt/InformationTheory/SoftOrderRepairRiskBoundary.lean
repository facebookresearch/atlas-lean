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
open Set MeasureTheory

/-- **How far can a wrong order constraint be trusted under uniform contrast noise?**
Observe a true gap $d$ plus a centered uniform error on $[-1,1]$. When the reading is
negative, move a fraction $t\in[0,1]$ of it toward zero; leave nonnegative readings alone.
For $-1\le d\le1$ the change in mean squared error from using the raw gap is
$t(1-d)^2[t(1-d)-(2+d)]/6$. At larger positive gaps the rule never acts. If reversals down
to $-b$, $0\le b\le1$, are possible, the repair never increases risk throughout the domain
exactly when $t(1+b)\le2-b$. In particular full repair is uniformly safe up to $b=1/2$.
At the most negative allowed gap the best fraction is $(2-b)/[2(1+b)]$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660, poses estimation of a linear coefficient under
quadratic loss in a Gaussian model. Proved here: safe partial order repair for uniform noise.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem soft_order_repair_risk_boundary (b : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    let Q := fun d t : ℝ => (∫ z in (-1:ℝ)..1,(z-t*min (d+z) 0)^2)/2
    let m := (2-b)/(2*(1+b))
    (∀ d∈Icc (-1:ℝ) 1,∀ t,Q d t-Q d 0=t*(1-d)^2*(t*(1-d)-(2+d))/6) ∧
      (∀ t∈Icc (0:ℝ) 1,(∀ d≥-b,Q d t≤Q d 0) ↔ t*(1+b)≤2-b) ∧
      ((∀ d≥-b,Q d 1≤Q d 0) ↔ b≤1/2) ∧ m∈Icc (0:ℝ) 1 ∧
      ∀ t,Q (-b) t-Q (-b) m=(1+b)^3*(t-m)^2/6 ∧ (Q (-b) t=Q (-b) m ↔ t=m) := by
  intro Q m
  have poly u v a c : (∫ z in u..v,(a*z+c)^2)=(a^2*(v^3-u^3))/3+a*c*(v^2-u^2)+c^2*(v-u) := by
    let F := fun z : ℝ => a^2*z^3/3+a*c*z^2+c^2*z
    have der z : HasDerivAt F ((a*z+c)^2) z := by
      convert (((((hasDerivAt_id z).pow 3).const_mul (a^2)).div_const 3).add
        (((hasDerivAt_id z).pow 2).const_mul (a*c))).add ((hasDerivAt_id z).const_mul (c^2))
        using 1 <;>
        first | rfl | simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => der z)
      ((by fun_prop : Continuous (fun z : ℝ => (a*z+c)^2)).intervalIntegrable _ _)]
    dsimp only [F]; ring
  have value d (hd : d∈Icc (-1:ℝ) 1) t : Q d t-Q d 0=t*(1-d)^2*(t*(1-d)-(2+d))/6 := by
    let F := fun z : ℝ => (z-t*min (d+z) 0)^2
    have int u v : IntervalIntegrable F volume u v :=
      (by fun_prop : Continuous F).intervalIntegrable _ _
    have lo : (∫ z in (-1:ℝ)..(-d),F z)=∫ z in (-1:ℝ)..(-d),((1-t)*z+(-t*d))^2 := by
      apply intervalIntegral.integral_congr; intro z hz
      rw [uIcc_of_le (by linarith only [hd.2])] at hz
      dsimp only [F]; rw [min_eq_left (by linarith only [hz.2] : d+z≤0)]; ring
    have hi : (∫ z in (-d)..1,F z)=∫ z in (-d)..1,((1:ℝ)*z+0)^2 := by
      apply intervalIntegral.integral_congr; intro z hz
      rw [uIcc_of_le (by linarith only [hd.1])] at hz
      dsimp only [F]; rw [min_eq_right (by linarith only [hz.1] : 0≤d+z)]; ring
    change (∫ z in (-1:ℝ)..1,F z)/2-_/2=_
    rw [←intervalIntegral.integral_add_adjacent_intervals (int (-1) (-d)) (int (-d) 1),
      lo,hi,poly,poly]
    simp only [zero_mul,sub_zero]; rw [integral_pow]; norm_num; ring
  have beyond d (hd : 1≤d) t : Q d t=Q d 0 := by
    dsimp only [Q]; congr 1; apply intervalIntegral.integral_congr; intro z hz
    rw [uIcc_of_le (by norm_num)] at hz; dsimp only
    rw [min_eq_right (by linarith only [hz.1,hd] : 0≤d+z)]; ring
  have safe t (ht : t∈Icc (0:ℝ) 1) : (∀ d≥-b,Q d t≤Q d 0) ↔ t*(1+b)≤2-b := by
    constructor
    · intro all; have h := sub_nonpos.mpr (all _ le_rfl)
      rw [value _ ⟨by linarith only [hb.2],by linarith only [hb.1]⟩] at h
      by_cases z : t=0
      · rw [z]; linarith only [hb.2]
      · have pp := lt_of_le_of_ne ht.1 (Ne.symm z); have u : 0<1- -b := by linarith only [hb.1]
        have a := nonpos_of_mul_nonpos_right (a:=t*(1- -b)^2)
          (by linarith only [h] : t*(1- -b)^2*(t*(1- -b)-(2+-b))≤0)
          (mul_pos pp (sq_pos_of_pos u))
        linarith only [a]
    · intro cap d hd; by_cases upper : d≤1
      · apply sub_nonpos.mp; rw [value _ ⟨by linarith only [hd,hb.2],upper⟩]
        have n : t*(1-d)-(2+d)≤0 := by
          nlinarith only [cap,hd,mul_nonneg ht.1 (show 0≤d+b by linarith only [hd])]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht.1 (sq_nonneg _)) n) (by norm_num)
      · exact (beyond _ (le_of_not_ge upper) _).le
  have ib : -b∈Icc (-1:ℝ) 1 := ⟨by linarith only [hb.2],by linarith only [hb.1]⟩
  have den : 0<1+b := by linarith only [hb.1]
  refine ⟨value,safe,?_,⟨div_nonneg (by linarith only [hb.2]) (by positivity),
    (div_le_one (by positivity)).mpr (by linarith only [hb.1])⟩,?_⟩
  · rw [safe 1 ⟨zero_le_one,le_rfl⟩]; constructor <;> intro h <;> linarith only [h]
  · intro t; have x := value _ ib t; have y := value _ ib m
    have eq : Q (-b) t-Q (-b) m=(1+b)^3*(t-m)^2/6 := by
      rw [show Q (-b) t-Q (-b) m=(Q (-b) t-Q (-b) 0)-(Q (-b) m-Q (-b) 0) by ring,x,y]
      dsimp only [m]; field_simp; ring
    refine ⟨eq,⟨?_,?_⟩⟩
    · intro h; rw [h,sub_self] at eq
      have z := (div_eq_zero_iff.mp eq.symm).resolve_right (by norm_num)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (pow_pos den 3).ne'))
    · rintro rfl; rfl

end InformationTheory
