/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Variance and mean repeat distance separate the widths of two uniform errors.**
The repeat distance is the expected absolute difference between independent copies
of a sum of independent uniform errors of widths $a\ge b>0$. In units of the wider
width its mean is $1/3+t^2/6-t^3/30$ with $t=b/a$. After division by the square root
of twelve times the variance it decreases strictly with the ratio, from an excluded
upper endpoint to an attained lower endpoint. At the thin-width boundary the shortfall
from $1/3$ is cubic in the width ratio, with leading coefficient $1/30$. The readings identify
both widths without observing the center of the distribution.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, uses independent uniform points of the unit
interval. The two-width recovery from repeat distances is proved here. -/
theorem uniform_pair_gini_shape (a b A B : ℝ) (pb : 0 < b) (ba : b ≤ a) (pB : 0 < B) (BA : B ≤ A) :
    let P := fun t : ℝ => (10+5*t^2-t^3)/30
    let F := fun t : ℝ => P t/sqrt (1+t^2)
    let obs := fun a b : ℝ => ((a^2+b^2)/12,a*P (b/a))
    (∃ q : ℝ → ℝ,ContinuousAt q 0 ∧ q 0=1/30 ∧ ∀ t∈Icc (0:ℝ) 1,1/3-F t=t^3*q t) ∧
      StrictAntiOn F (Icc 0 1) ∧ (∀ z : ℝ,(∃! t,t∈Ioc (0:ℝ) 1 ∧ F t=z) ↔
      z∈Ico (14/(30*sqrt 2)) (1/3)) ∧ (obs a b=obs A B ↔ a=A ∧ b=B) := by
  intro P F obs; have pa := pb.trans_le ba; have pA := pB.trans_le BA
  have root (x : ℝ) : 0<1+x^2 := by positivity
  have cont : Continuous F := by
    dsimp only [F,P]; fun_prop (disch := exact fun x => (sqrt_pos.mpr (root x)).ne')
  have dec : StrictAntiOn F (Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) cont.continuousOn; intro x hx
    rw [interior_Icc] at hx; let y := sqrt (1+x^2); have py : 0<y := sqrt_pos.mpr (root _)
    have sq : y^2=1+x^2 := sq_sqrt (root _).le
    have n := (((hasDerivAt_const x (10:ℝ)).add ((hasDerivAt_pow 2 x).const_mul 5)).sub
      (hasDerivAt_pow 3 x)).div_const 30
    have d := (((hasDerivAt_pow 2 x).const_add 1).sqrt (root _).ne')
    have der : deriv F x= -(x^2*(1-x)*(3-2*x))/(30*y^3) := by
      rw [show deriv F x=_ from (n.div d py.ne').deriv]
      change (((0+5*(2*x^1)-3*x^2)/30)*y-((10+5*x^2-x^3)/30)*(2*x^1/(2*y)))/y^2=_
      field_simp [py.ne']; linear_combination (10*x-3*x^2)*sq
    rw [der]; exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos
      (mul_pos (sq_pos_of_pos hx.1) (sub_pos.mpr hx.2)) (by linarith only [hx.2]))) (by positivity)
  have zero : F 0=1/3 := by norm_num [F,P]
  have one : F 1=14/(30*sqrt 2) := by norm_num [F,P]; ring
  let q := fun t : ℝ => (20-25*t+10*t^2-t^3)/(900*(1+t^2)*(1/3+F t))
  have reg : ContinuousAt q 0 := by
    apply ContinuousAt.div <;> first | fun_prop | norm_num [zero]
  refine ⟨⟨q,reg,by norm_num [q,zero],?_⟩,dec,?_,?_⟩
  · intro t ht; have r := sqrt_pos.mpr (root t); have sq := sq_sqrt (root t).le
    have pos : 0<P t := by
      dsimp only [P]; nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht.2),sq_nonneg t]
    have hf : 0<F t := div_pos pos r
    have dn : 0<900*(1+t^2)*(1/3+F t) := by positivity
    change 1/3-F t=t^3*(_/_); rw [←mul_div_assoc]; apply (eq_div_iff dn.ne').mpr
    have f : F t*sqrt (1+t^2)=P t := div_mul_cancel₀ _ r.ne'
    have fsq : (F t)^2*(1+t^2)=(P t)^2 := by rw [←sq,←mul_pow,f]
    dsimp only [P] at fsq; linear_combination -900*fsq
  · intro z; constructor
    · rintro ⟨t,⟨h,e⟩,_⟩; rw [←e,←one,←zero]; exact ⟨dec.antitoneOn ⟨h.1.le,h.2⟩
        ⟨by norm_num,le_rfl⟩ h.2,dec ⟨le_rfl,by norm_num⟩ ⟨h.1.le,h.2⟩ h.1⟩
    · intro h; have hz : z∈Icc (F 1) (F 0) := ⟨one ▸ h.1,zero ▸ h.2.le⟩
      obtain ⟨t,ht,e⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ)≤1) cont.continuousOn hz
      have pos := lt_of_le_of_ne ht.1 (by rintro rfl; rw [zero] at e; linarith only [h.2,e])
      exact ⟨t,⟨⟨pos,ht.2⟩,e⟩,fun u hu => dec.injOn ⟨hu.1.1.le,hu.1.2⟩ ht (hu.2.trans e.symm)⟩
  · have norm a b (ap : 0<a) : (obs a b).2/sqrt (12*(obs a b).1)=F (b/a) := by
      have sq : 12*((a^2+b^2)/12)=a^2*(1+(b/a)^2) := by field_simp
      dsimp only [obs,F]; rw [sq,sqrt_mul (sq_nonneg a),sqrt_sq ap.le]; field_simp
    constructor
    · intro eq; have r : b/a=B/A := dec.injOn ⟨(div_pos pb pa).le,(div_le_one pa).mpr ba⟩
        ⟨(div_pos pB pA).le,(div_le_one pA).mpr BA⟩ (by rw [←norm a b pa,←norm A B pA,eq])
      have v := congrArg Prod.fst eq; change (a^2+b^2)/12=(A^2+B^2)/12 at v
      have rb := (div_eq_div_iff pa.ne' pA.ne').mp r
      have id : (a^2-A^2)*(A^2+B^2)=0 := by
        linear_combination 12*A^2*v-(b*A+B*a)*rb
      have same := (sq_eq_sq₀ pa.le pA.le).mp (sub_eq_zero.mp
        ((mul_eq_zero.mp id).resolve_right (by positivity)))
      subst A; exact ⟨rfl,(div_left_inj₀ pa.ne').mp r⟩
    · rintro ⟨rfl,rfl⟩; rfl

end MathlibExt.Probability
