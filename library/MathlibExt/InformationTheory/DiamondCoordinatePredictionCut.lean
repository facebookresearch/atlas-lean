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
open Real MeasureTheory

/-- **A golden-ratio cut predicts one absolute diamond coordinate from a bit of the other.**
Let a point be uniform in the unit diamond. Given $w=1-|X|$, the height $|Y|$ is uniform
between zero and $w$; the joint density in this triangle is two. For $0<t<1$, a bit says
whether $w<t$. Under squared loss the best two reports are $t/3$ and $(1+t+t^2)/(3(1+t))$.
Relative to
the best constant report the gain is $t^2(1-t)/(9(1+t))$. It has a unique maximum at
$t=(\sqrt5-1)/2$, not at the cut that gives equiprobable bit values.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.16, p. 177 (coordinates in a uniform planar norm ball).
Proved here: the two reconstruction levels and the optimal squared-error cut for the diamond.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem diamond_coordinate_prediction_cut :
    let part := fun t u : ℝ => 2*(∫ w in (0:ℝ)..t, ∫ y in (0:ℝ)..w,(y-u)^2)
    let risk := fun t a b => part t a+part 1 b-part t b
    let lo := fun t : ℝ => t/3; let hi := fun t : ℝ => (1+t+t^2)/(3*(1+t))
    let gain := fun t : ℝ => t^2*(1-t)/(9*(1+t)); let g := (sqrt 5-1)/2
    g∈Set.Ioo (0:ℝ) 1 ∧ ∀ t∈Set.Ioo (0:ℝ) 1,∀ a b : ℝ,
      risk t a b=1/18-gain t+t^2*(a-lo t)^2+(1-t^2)*(b-hi t)^2 ∧
      (risk t a b=1/18-gain g ↔ t=g ∧ a=lo g ∧ b=hi g) ∧ 1/18-gain g≤risk t a b := by
  intro part risk lo hi gain g
  have inside w u : (∫ y in (0:ℝ)..w,(y-u)^2)=w^3/3-u*w^2+u^2*w := by
    simp_rw [show ∀ y : ℝ,(y-u)^2=y^2-(2*u)*y+u^2 by intro y; ring]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul,integral_id,integral_pow,intervalIntegral.integral_const]
    simp; ring
  have piece t u : part t u=t^4/6-(2*u/3)*t^3+u^2*t^2 := by
    dsimp only [part]; simp_rw [inside]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_id,integral_pow,integral_pow]; simp; ring
  have rt := sq_sqrt (by norm_num : (0:ℝ)≤5); have rp := sqrt_nonneg (5:ℝ)
  have gl : 1/2<g := by dsimp only [g]; nlinarith only [rt,rp]
  have gu : g<1 := by dsimp only [g]; nlinarith only [rt,rp]
  have root : g^2+g=1 := by dsimp only [g]; nlinarith only [rt]
  have gp := (by norm_num : (0:ℝ)<1/2).trans gl
  refine ⟨⟨gp,gu⟩,?_⟩; intro t ht a b
  have td : 1+t≠0 := (show 0<1+t by linarith only [ht.1]).ne'
  have gd : 1+g≠0 := (show 0<1+g by linarith only [gp]).ne'
  have loss : risk t a b=1/18-gain t+t^2*(a-lo t)^2+(1-t^2)*(b-hi t)^2 := by
    dsimp only [risk]; rw [piece,piece,piece]; dsimp only [hi,lo,gain]; field_simp [td]; ring
  have rootDiv : (1-g)/(1+g)=2*g-1 := (div_eq_iff gd).mpr (by linear_combination -2*root)
  have val : gain g=(2*g-1)*g^2/9 := by
    dsimp only [gain]; rw [←rootDiv]; field_simp [gd]
  have cancel : gain t*(9*(1+t))=t^2*(1-t) := by dsimp only [gain]; field_simp [td]
  have gap : (gain g-gain t)*(9*(1+t))=(t-g)^2*(t+2*g-1) := by
    rw [sub_mul,val,cancel]; linear_combination 2*t*g*root
  have pp : 0<t+2*g-1 := by linarith only [gl,ht.1]
  have den : 0<9*(1+t) := by linarith only [ht.1]
  have ge : 0≤gain g-gain t :=
    (mul_nonneg_iff_of_pos_right den).mp (gap ▸ mul_nonneg (sq_nonneg _) pp.le)
  have rem : 0<1-t^2 := by
    nlinarith only [mul_pos (sub_pos.mpr ht.2) (by linarith only [ht.1] : 0<1+t)]
  have na := mul_nonneg (sq_nonneg t) (sq_nonneg (a-lo t))
  have nb := mul_nonneg rem.le (sq_nonneg (b-hi t))
  refine ⟨loss,⟨?_,?_⟩,by linarith only [loss,ge,na,nb]⟩
  · intro e; have z : gain g-gain t=0 := by linarith only [loss,e,ge,na,nb]
    rw [z,zero_mul] at gap
    have tg := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp gap.symm).resolve_right pp.ne'))
    have ax : t^2*(a-lo t)^2=0 := by linarith only [loss,e,ge,na,nb]
    have bx : (1-t^2)*(b-hi t)^2=0 := by linarith only [loss,e,ge,na,nb]
    rw [tg] at ax bx
    have first := (mul_eq_zero.mp ax).resolve_left (pow_ne_zero 2 gp.ne')
    exact ⟨tg,sub_eq_zero.mp (sq_eq_zero_iff.mp first),
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp bx).resolve_left (tg ▸ rem.ne')))⟩
  · rintro ⟨rfl,rfl,rfl⟩; rw [loss]; ring

end InformationTheory
