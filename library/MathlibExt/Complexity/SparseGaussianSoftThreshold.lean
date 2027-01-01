/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

private lemma clipError (z m t : ℝ) (pt : 0 ≤ t) (pm : 0 ≤ m) :
    (z-max (-t) (min t (z+m)))^2≤(z-t)^2 := by
  rcases le_total (z+m) (-t) with lo|lo
  · rw [min_eq_right (lo.trans (by linarith)),max_eq_left lo]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (show z≤0 by linarith only [lo,pm,pt]) pt]
  · rcases le_total (z+m) t with hi|hi
    · rw [min_eq_right hi,max_eq_right lo]; have v : m≤t-z := by linarith only [hi]
      nlinarith only [pow_le_pow_left₀ pm v 2]
    · simp [min_eq_left hi,max_eq_right (show -t≤t by linarith)]

private lemma zeroError (z t : ℝ) (pt : 0 ≤ t) :
    (z-max (-t) (min t z))^2=max (|z|-t) 0^2 := by
  rcases le_total z (-t) with lo|lo
  · rw [min_eq_right (lo.trans (by linarith)),max_eq_left lo,abs_of_nonpos (by linarith),
      max_eq_left (by linarith)]; ring
  · rcases le_total t z with hi|hi
    · rw [min_eq_left hi,max_eq_right (by linarith),abs_of_nonneg (pt.trans hi),
        max_eq_left (sub_nonneg.mpr hi)]
    · rw [min_eq_right hi,max_eq_right lo,max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨lo,hi⟩)),
        sub_self]

/-- **The sharp sparse normal-means risk of soft thresholding has a unique optimal threshold.**
For standard normal noise $Z$ and $t\ge0$, subtract the projection of each observation onto $[-t,t]$
from that observation. On vectors supported in a set of $k>0$ coordinates, with $l>0$
remaining coordinates, the least upper bound of the sum of squared-error risks is
$k(1+t^2)+l\,\mathbb E[(|Z|-t)_+^2]$. The unique optimal threshold $b$ is positive
and solves $kb=l\,\mathbb E[(|Z|-b)_+]$. Moving the threshold to $t\ge0$ increases this
worst risk by at least $k(t-b)^2$. The upper bound is approached by taking the unrestricted
signals to positive infinity together.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the standard Gaussian density and its
tails. The exact sparse worst-risk envelope and optimal soft threshold are proved here. -/
theorem sparse_gaussian_soft_threshold {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I)
    (hs : S.Nonempty) (hc : (univ \ S).Nonempty) :
    let μ := gaussianReal 0 1
    let clip := fun t x : ℝ => max (-t) (min t x)
    let R := fun t m => ∫ z : ℝ,(z-clip t (z+m))^2 ∂μ
    let U := fun t z : ℝ => max (|z|-t) 0
    let H := fun t => ∫ z,U t z ∂μ
    let total := fun t => (S.card:ℝ)*(1+t^2)+((univ\S).card:ℝ)*(∫ z,(U t z)^2 ∂μ)
    (∀ t≥0,IsLUB {v | ∃ m : I → ℝ,(∀ i,i∉S → m i=0) ∧ v=∑ i,R t (m i)} (total t)) ∧
      ∃ b>0,(S.card:ℝ)*b=((univ\S).card:ℝ)*H b ∧
        (∀ t≥0,(S.card:ℝ)*t=((univ\S).card:ℝ)*H t ↔ t=b) ∧
        ∀ t≥0,total b+(S.card:ℝ)*(t-b)^2≤total t := by
  classical
  intro μ clip R U H total
  let k := (S.card:ℝ); let l := ((univ\S).card:ℝ)
  have pk : 0<k := by dsimp only [k]; exact_mod_cast card_pos.mpr hs
  have pl : 0<l := by dsimp only [l]; exact_mod_cast card_pos.mpr hc
  have lp : MemLp (fun z : ℝ => z) 2 μ := memLp_id_gaussianReal 2
  have intZ := lp.integrable (by norm_num); have int2 := lp.integrable_sq
  have mean : (∫ z : ℝ,z ∂μ)=0 := integral_id_gaussianReal
  have moment : (∫ z : ℝ,z^2 ∂μ)=1 := by
    have h := variance_eq_sub lp
    change Var[fun z : ℝ => z; μ]= (∫ z : ℝ,z^2 ∂μ)-(∫ z : ℝ,z ∂μ)^2 at h
    rw [mean,zero_pow (by decide : 2≠0),
      sub_zero] at h; exact h.symm.trans variance_fun_id_gaussianReal
  have shifted t : Integrable (fun z : ℝ => (z-t)^2) μ ∧ (∫ z : ℝ,(z-t)^2 ∂μ)=1+t^2 := by
    have eq : (fun z : ℝ => (z-t)^2)=fun z => z^2-(2*t)*z+t^2 := by ext; ring
    rw [eq]; have f := int2.sub (intZ.const_mul (2*t)); refine ⟨f.add (integrable_const _),?_⟩
    rw [integral_add (f := fun z : ℝ => z^2-2*t*z) (g := fun _ => t^2) f (integrable_const _),
      integral_sub int2 (intZ.const_mul _),integral_const_mul,mean,moment]; simp
  have lim t (pt : 0≤t) : Tendsto (fun n : ℕ => R t n) atTop (𝓝 (1+t^2)) := by
    rw [←(shifted t).2]
    have meas (n : ℕ) : AEStronglyMeasurable (fun z : ℝ => (z-clip t (z+n))^2) μ := by
      dsimp only [clip]; fun_prop
    apply tendsto_integral_of_dominated_convergence (fun z => (z-t)^2) meas (shifted t).1
    · intro n; filter_upwards with z; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact clipError z n t pt (Nat.cast_nonneg _)
    · filter_upwards with z; apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop.eventually_ge_atTop (t-z:ℝ))] with n hn
      simp [clip,min_eq_left (show t≤z+n by linarith only [hn]),
        max_eq_right (show -t≤t by linarith)]
  have iu t : Integrable (U t) μ := ((intZ.abs.sub (integrable_const t)).sup (integrable_const 0))
  have iu2 t : Integrable (fun z => U t z^2) μ := by
    apply Integrable.mono' ((shifted (-|t|)).1.add (shifted |t|).1) (by dsimp only [U]; fun_prop)
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; dsimp only [U,Pi.add_apply]
    rcases abs_cases t with h|h <;> rcases abs_cases z with e|e <;> rw [h.1,
      e.1] <;> rcases max_cases _ (0:ℝ) with m|m <;> rw [m.1] <;> nlinarith only [sq_nonneg (z+t),
      sq_nonneg (z-t)]
  have risk0 t (pt : 0≤t) : R t 0=∫ z,(U t z)^2 ∂μ := by
    apply integral_congr_ae; filter_upwards with z; simpa only [add_zero] using zeroError z t pt
  have bd t (pt : 0≤t) m : R t m≤1+t^2 := by
    rcases le_total 0 m with pm|pm
    · rw [←(shifted t).2]
      exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) (shifted
        _).1 (Filter.Eventually.of_forall fun z => clipError z m t pt pm)
    · rw [←neg_sq t,←(shifted (-t)).2]
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) (shifted _).1
      filter_upwards with z; have h := clipError (-z) (-m) t pt (neg_nonneg.mpr pm)
      have sym : max (-t) (min t (-z+ -m))= -clip t (z+m) := by
        dsimp only [clip]; simp only [max_def,min_def]; split_ifs <;> linarith
      rw [sym] at h; nlinarith only [h]
  constructor
  · intro t pt; constructor
    · rintro _ ⟨m,h,rfl⟩; rw [←sum_filter_add_sum_filter_not (s := univ) (p := (·∈S))]
      simp only [filter_mem_eq_inter,univ_inter]; dsimp only [total]
      have e : univ.filter (fun i => i∉S)=univ\S := by ext; simp
      rw [e]; apply add_le_add
      · simpa [mul_add] using sum_le_sum (s := S) (fun i _ => bd t pt (m i))
      · apply le_of_eq; calc
          _ = ∑ _∈univ\S,R t 0 := sum_congr rfl (fun i hi => by rw [h i (mem_sdiff.mp hi).2])
          _ = _ := by simp [risk0 t pt]
    · intro y upper; have seq n : k*R t (n:ℕ)+l*R t 0≤y := by
        have v := upper (show (∑ i,R t (if i∈S then (n:ℝ) else 0))∈{v | ∃ m : I → ℝ,(∀ i,
          i∉S → m i=0) ∧ v=∑ i,R t (m i)} from ⟨_,fun i hi => ite_eq_right hi,rfl⟩)
        have e : (∑ i,R t (if i∈S then (n:ℝ) else 0))=k*R t n+l*R t 0 := by
          simp_rw [apply_ite (R t)]; rw [sum_ite]; simp [k,l,filter_not]
        exact e ▸ v
      dsimp only [total]; rw [←risk0 t pt]
      exact le_of_tendsto ((lim t pt).const_mul k |>.add_const (l*R t 0)) (Eventually.of_forall seq)
  · have anti : Antitone H := fun a b h => integral_mono (iu _) (iu _) (fun z => max_le_max_right _
      (sub_le_sub_left h _))
    have lip : LipschitzWith 1 H := by
      apply LipschitzWith.of_dist_le_mul; intro a b
      simp only [NNReal.coe_one,one_mul,Real.dist_eq]; rw [←integral_sub (iu _) (iu _)]
      calc |∫ z,U a z-U b z ∂μ| ≤ ∫ z,|U a z-U b z| ∂μ := abs_integral_le_integral_abs
           _ ≤ ∫ _ : ℝ,|a-b| ∂μ := integral_mono ((iu a).sub (iu b)).abs (integrable_const _) (fun
             z => by
             have e := abs_max_sub_max_le_abs (|z|-a) (|z|-b) 0
             simpa only [U,sub_sub_sub_cancel_left,abs_sub_comm b a] using e)
           _ = _ := by simp
    have pH : 0<H 0 := by
      have nn := integral_nonneg (μ := μ) (fun z => le_max_right (|z|-0) 0)
      apply lt_of_le_of_ne nn; intro eq
      have zero := (integral_eq_zero_iff_of_nonneg (fun z => le_max_right (|z|-0) 0) (iu 0)).mp
        eq.symm
      have e : (∫ z : ℝ,z^2 ∂μ)=0 := by
        apply integral_eq_zero_of_ae; filter_upwards [zero] with z hz; simp at hz; simp [hz]
      linarith only [e,moment]
    let score := fun t => k*t-l*H t; let hi := l*H 0/k
    have ph : 0<hi := div_pos (mul_pos pl pH) pk
    have st : StrictMono score := fun x y h => by
      dsimp only [score]
      linarith only [mul_lt_mul_of_pos_left h pk,mul_le_mul_of_nonneg_left (anti h.le) pl.le]
    have upper : 0≤score hi := by
      have eq : k*hi=l*H 0 := by dsimp only [hi]; field_simp
      dsimp only [score]; rw [eq]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (anti ph.le) pl.le)
    have lo : score 0<0 := by dsimp only [score]; nlinarith only [mul_pos pl pH]
    obtain ⟨b,_,root⟩ := intermediate_value_Icc ph.le (show Continuous score from
      (continuous_const.mul continuous_id).sub (continuous_const.mul lip.continuous)).continuousOn
      ⟨lo.le,upper⟩
    refine ⟨b,st.lt_iff_lt.mp (root ▸ lo),sub_eq_zero.mp root,
      fun t _ => ⟨fun e => st.injective ((sub_eq_zero.mpr e).trans root.symm),
      fun e => e ▸ sub_eq_zero.mp root⟩,?_⟩
    intro t _
    have point z : U b z^2-2*(t-b)*U b z≤U t z^2 := by
      dsimp only [U]; rw [max_def,max_def]
      split_ifs <;> nlinarith [sq_nonneg (t-b),sq_nonneg (|z|-b),sq_nonneg (|z|-t)]
    have e := integral_mono ((iu2 b).sub ((iu b).const_mul (2*(t-b)))) (iu2 t) point
    change (∫ z,(U b z^2-2*(t-b)*U b z) ∂μ)≤_ at e
    rw [integral_sub (iu2 b) ((iu b).const_mul _),integral_const_mul] at e
    dsimp only [total]; change k*(1+b^2)+l*_+k*(t-b)^2≤k*(1+t^2)+l*_
    have id : k*b=l*H b := sub_eq_zero.mp root
    nlinarith only [mul_le_mul_of_nonneg_left e pl.le,congrArg (fun v => 2*(t-b)*v) id]

end MathlibExt.Probability
