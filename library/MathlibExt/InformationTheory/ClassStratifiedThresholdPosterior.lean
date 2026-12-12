/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

namespace InformationTheory
open Real Set MeasureTheory

/-- **The posterior median in a class-stratified uniform threshold experiment.**
A threshold has a uniform prior on the unit interval. Conditional on the threshold, independently
draw one uniform feature from each side, with observed $0<x<y<1$. On the bracket the posterior
density is proportional to $1/[t(1-t)]$, so the posterior is uniform in log-odds coordinates.
Its median odds are the geometric mean of the two observed odds. This median lies below the
ordinary midpoint exactly when $x+y<1$, and equals it exactly for a symmetric bracket.
The posterior mean is a ratio of two log increments, not the arithmetic midpoint in general.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.6, pp. 661–662 (Bayesian estimation).
Proved here: the normalised CDF for this likelihood, its median comparison and its mean.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem class_stratified_threshold_posterior (x y : ℝ) (xp : 0 < x) (xy : x < y)
    (yu : y < 1) :
    let o := fun t : ℝ => t/(1-t); let g := fun t : ℝ => log t-log (1-t)
    let Z := ∫ t in x..y,1/(t*(1-t)); let r := sqrt (o x*o y); let m := r/(1+r)
    (∀ u∈Icc x y,(∫ t in x..u,1/(t*(1-t)))=g u-g x) ∧
      0<Z ∧ m∈Ioo x y ∧
      (∀ u∈Icc x y,(∫ t in x..u,1/(t*(1-t)))/Z=1/2 ↔ u=m) ∧
      (m<(x+y)/2 ↔ x+y<1) ∧ (m=(x+y)/2 ↔ x+y=1) ∧
      (∫ t in x..y,t/(t*(1-t)))/Z=(log (1-x)-log (1-y))/(g y-g x) := by
  intro o g Z r m; have yp := xp.trans xy; have xu := xy.trans yu
  have op t (p : t∈Ioo (0:ℝ) 1) : 0<o t := div_pos p.1 (sub_pos.mpr p.2)
  have ox := op _ ⟨xp,xu⟩; have oy := op _ ⟨yp,yu⟩
  have mono : StrictMonoOn o (Ioo 0 1) := by
    intro a pa b pb less; dsimp only [o]; rw [div_lt_div_iff₀ (sub_pos.mpr pa.2) (sub_pos.mpr pb.2)]
    linarith only [less]
  have go t (p : t∈Ioo (0:ℝ) 1) : g t=log (o t) := (log_div p.1.ne' (sub_pos.mpr p.2).ne').symm
  have cum u (hu : u∈Icc x y) : (∫ t in x..u,1/(t*(1-t)))=g u-g x := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t h; rw [uIcc_of_le hu.1] at h; have tp := xp.trans_le h.1
      have tu := (h.2.trans hu.2).trans_lt yu
      have der := ((hasDerivAt_id t).const_sub 1).log (sub_pos.mpr tu).ne'
      convert (hasDerivAt_log tp.ne').sub der using 1 <;>
        first | rfl | simp; field_simp; ring
    · apply ContinuousOn.intervalIntegrable; apply continuousOn_const.div (by fun_prop)
      intro t h; rw [uIcc_of_le hu.1] at h
      exact mul_ne_zero (xp.trans_le h.1).ne' (sub_pos.mpr ((h.2.trans hu.2).trans_lt yu)).ne'
  have zval := cum y ⟨xy.le,le_rfl⟩; change Z=g y-g x at zval
  have inc : StrictMonoOn g (Ioo 0 1) := fun a pa b pb l => by
    rw [go a pa,go b pb]; exact log_lt_log (op a pa) (mono pa pb l)
  have zp : 0<Z := zval ▸ sub_pos.mpr (inc ⟨xp,xu⟩ ⟨yp,yu⟩ xy)
  have rp : 0<r := sqrt_pos.mpr (mul_pos ox oy)
  have rs : r^2=o x*o y := sq_sqrt (mul_nonneg ox.le oy.le)
  have om : o m=r := by dsimp only [o,m]; field_simp; ring
  have mi : m∈Ioo (0:ℝ) 1 :=
    ⟨div_pos rp (by positivity),(div_lt_one (by positivity)).mpr (by linarith)⟩
  have ax := mono (show x∈Ioo (0:ℝ) 1 from ⟨xp,xu⟩) ⟨yp,yu⟩ xy
  have med : m∈Ioo x y := by
    constructor
    · apply (mono.lt_iff_lt ⟨xp,xu⟩ mi).mp; rw [om]
      exact (sq_lt_sq₀ ox.le rp.le).mp (by
        rw [rs]; nlinarith only [mul_lt_mul_of_pos_left ax ox])
    · apply (mono.lt_iff_lt mi ⟨yp,yu⟩).mp; rw [om]
      exact (sq_lt_sq₀ rp.le oy.le).mp (by
        rw [rs]; nlinarith only [mul_lt_mul_of_pos_right ax oy])
  have twice : 2*g m=g x+g y := by
    rw [go _ mi,om,go _ ⟨xp,xu⟩,go _ ⟨yp,yu⟩,←log_mul ox.ne' oy.ne',←rs,log_pow]; norm_num
  let u := (x+y)/2; have ui : u∈Ioo (0:ℝ) 1 := ⟨by dsimp [u]; linarith,by dsimp [u]; linarith⟩
  have diff : ((o u)^2-r^2)*((1-u)^2*(1-x)*(1-y))=(1-x-y)*(x-y)^2/4 := by
    rw [rs]; dsimp only [o]
    field_simp [(sub_pos.mpr ui.2).ne',(sub_pos.mpr xu).ne',(sub_pos.mpr yu).ne']
    dsimp only [u]; ring
  have den := mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr ui.2)) (sub_pos.mpr xu)) (sub_pos.mpr yu)
  have gap := sq_pos_of_ne_zero (sub_ne_zero.mpr xy.ne)
  refine ⟨cum,zp,med,?_,?_,?_,?_⟩
  · intro t ht; rw [cum t ht,div_eq_iff zp.ne',zval]; constructor
    · intro eq; exact inc.injOn ⟨xp.trans_le ht.1,ht.2.trans_lt yu⟩ mi (by linarith only [eq,twice])
    · rintro rfl; linarith only [twice]
  · change m<u ↔ _; rw [←mono.lt_iff_lt mi ui,om,←sq_lt_sq₀ rp.le (op u ui).le]; constructor
    · intro lt; by_contra! opp
      nlinarith only [diff,mul_pos (sub_pos.mpr lt) den,
        mul_nonpos_of_nonpos_of_nonneg (by linarith : 1-x-y≤0) gap.le]
    · intro lt; by_contra! no
      nlinarith only [diff,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr no) den.le,
        mul_pos (by linarith : 0<1-x-y) gap]
  · change m=u ↔ _; constructor
    · intro eq; rw [←eq,om,sub_self,zero_mul] at diff
      rcases mul_eq_zero.mp (by linarith only [diff] : (1-x-y)*(x-y)^2=0) with z|z <;> linarith
    · intro eq; have z : (o u)^2=r^2 := by
          rw [show 1-x-y=0 by linarith only [eq],zero_mul,zero_div] at diff
          exact sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_right den.ne')
      apply mono.injOn mi ui; rw [om]; exact ((sq_eq_sq₀ (op u ui).le rp.le).mp z).symm
  · rw [zval]; congr 1; have eq : (∫ t in x..y,t/(t*(1-t)))=∫ t in x..y,1/(1-t) := by
      apply intervalIntegral.integral_congr; intro t ht; rw [uIcc_of_le xy.le] at ht
      field_simp [(xp.trans_le ht.1).ne']
    rw [eq]; let f := fun t : ℝ => -log (1-t)
    have der t (h : t∈uIcc x y) : HasDerivAt f (1/(1-t)) t := by
      rw [uIcc_of_le xy.le] at h
      convert (((hasDerivAt_id t).const_sub 1).log (sub_pos.mpr (h.2.trans_lt yu)).ne').neg using 1
      · rfl
      · simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (by
      apply ContinuousOn.intervalIntegrable; apply continuousOn_const.div (by fun_prop)
      intro t ht; rw [uIcc_of_le xy.le] at ht; exact (sub_pos.mpr (ht.2.trans_lt yu)).ne')]
    dsimp only [f]; ring

end InformationTheory
