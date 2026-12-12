/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set MeasureTheory ProbabilityTheory
open scoped Topology

/-- **A Gaussian tail has a unique variance-minimizing proposal among Gaussian shifts of
variance one.** Estimate the upper tail above $t$ of the unit standard normal with the Gaussian
proposal $N(a,1)$ and the exact likelihood weight. Its second moment is
$M(a)=e^{a^2}\Phi(-t-a)$. It has a unique minimizer $b>0$, the unique solution of
$2b=\phi(-t-b)/\Phi(-t-b)$. Every other shift pays at least $(a-b)^2/2$ in excess
log second moment. The mean of the reweighted indicator is independent of $a$, so the
same choice minimizes its variance.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the standard normal density and tail.
The likelihood-weighted second moment, its unique optimal proposal shift and the quantitative
optimality gap are proved here. -/
theorem gaussian_tail_proposal_shift (t : ℝ) :
    let f := fun a => gaussianPDFReal a 1
    let F := cdf (gaussianReal 0 1)
    let Z := fun a => ∫ x in Ioi t,(f 0 x/f a x)^2*f a x
    (∀ a,(∫ x in Ioi t,(f 0 x/f a x)*f a x)=F (-t)) ∧
      (∀ a,Z a=exp (a^2)*F (-t-a)) ∧
      ∃ b>0,(2*b=f 0 (-t-b)/F (-t-b)) ∧
        (∀ a,2*a=f 0 (-t-a)/F (-t-a) ↔ a=b) ∧
        (∀ a,log (Z b)+(a-b)^2/2≤log (Z a)) ∧ (∀ a,Z a=Z b ↔ a=b) := by
  intro f F Z
  have fp a x : 0<f a x := gaussianPDFReal_pos _ _ _ one_ne_zero
  have pos x : 0<F x := (cdf_nonneg _ (x-1)).trans_lt (strictMono_cdf_gaussianReal 0 one_ne_zero
    (by linarith : x-1<x))
  have tail a : (∫ x in Ioi t,f a x)=F (a-t) := by
    have h := gaussianReal_apply_eq_integral a (v := 1) one_ne_zero (Ioi t)
    have e := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (integral_nonneg (fun x => (fp a x).le))] at e
    change (gaussianReal a 1).real (Ioi t)=_ at e
    rw [←e,←compl_Iic,measureReal_compl measurableSet_Iic,
      show (gaussianReal a 1).real univ=1 by
      simp,←cdf_eq_real,cdf_gaussianReal_eq_std a t one_ne_zero]
    rw [show a-t= -(t-a) by ring]; simpa [F] using (cdf_gaussianReal_neg (t-a)).symm
  have ratio a x : f 0 x/f a x=exp (a^2/2-a*x) := by
    dsimp only [f]; rw [gaussianPDFReal_def,gaussianPDFReal_def]; push_cast
    simp only [mul_one,sub_zero]; rw [mul_div_mul_left _ _ (by positivity),←exp_sub]; congr 1; ring
  have tilt a x : f 0 x*exp (-a*x)=exp (a^2/2)*f (-a) x := by
    have e := (div_eq_iff (fp (-a) x).ne').mp (ratio (-a) x)
    rw [e,mul_comm _ (f (-a) x),mul_assoc,←exp_add]; rw [mul_comm]; congr 2; ring
  have rep a : Z a=exp (a^2)*F (-t-a) := by
    have cell x : (f 0 x/f a x)^2*f a x=exp (a^2)*f (-a) x := by
      rw [pow_two,mul_assoc,div_mul_cancel₀ _ (fp a x).ne',ratio,
        show a^2/2-a*x=a^2/2+(-a*x) by
        ring,exp_add]; rw [mul_assoc,mul_comm _ (f 0 x),tilt,←mul_assoc,←exp_add]; congr 2; ring
    dsimp only [Z]; simp_rw [cell]; rw [integral_const_mul,tail]; congr 2; ring
  refine ⟨fun a => ?_,rep,?_⟩
  · simp only [div_mul_cancel₀ _ (fp a _).ne']; simpa using tail 0
  let H := fun a => a^2/2+log (F (-t-a))
  let G := fun a => a^2+log (F (-t-a))
  let S := fun a => 2*a-f 0 (-t-a)/F (-t-a)
  have logZ a : log (Z a)=G a := by rw [rep,log_mul (exp_pos _).ne' (pos _).ne',log_exp]
  have obj a : HasDerivAt G (S a) a := by
    apply (((hasDerivAt_id a).pow 2).add (((hasDerivAt_stdNormal_cdf (-t-a)).comp a ((hasDerivAt_id
      a).const_sub (-t))).log (pos _).ne')).congr_deriv
    dsimp only [S,f,F,id_eq,Function.comp_apply]; push_cast; ring
  have dh a : HasDerivAt H (S a-a) a := by
    have e : H=fun x => G x-x^2/2 := by ext x; dsimp [H,G]; ring
    rw [e]; apply ((obj a).sub (((hasDerivAt_id a).pow 2).div_const 2)).congr_deriv; dsimp; ring
  let P := fun a x => f 0 x*exp (-a*x-H a)
  have law a : IntegrableOn (P a) (Ioi t) ∧ (∫ x in Ioi t,P a x)=1 := by
    have e : P a=fun x => (exp (a^2/2)*exp (-H a))*f (-a) x := by
      ext x; dsimp only [P]; rw [sub_eq_add_neg,exp_add,←mul_assoc,tilt]; ring
    rw [e]; refine ⟨(integrable_gaussianPDFReal (-a) 1).integrableOn.const_mul _,?_⟩
    rw [integral_const_mul,tail,exp_neg]; dsimp only [H]
    rw [exp_add,exp_log (pos _),show -a-t= -t-a by ring]; field_simp [(pos _).ne']
  have cv : ConvexOn ℝ univ H := by
    refine ⟨convex_univ,?_⟩; intro a _ b _ s u ps pu sum
    simp only [smul_eq_mul]; let c := s*a+u*b; let h := s*H a+u*H b
    have cmp x : exp (H c-h)*P c x≤s*P a x+u*P b x := by
      have eq : -c*x-h=s*(-a*x-H a)+u*(-b*x-H b) := by dsimp [c,h]; ring
      have e := (convexOn_exp.2 (mem_univ (-a*x-H a)) (mem_univ (-b*x-H b)) ps pu sum)
      simp only [smul_eq_mul] at e; dsimp only [P]
      rw [mul_left_comm,←exp_add,show H c-h+(-c*x-H c)= -c*x-h by ring,eq]
      linarith only [mul_le_mul_of_nonneg_left e (fp 0 x).le]
    have cmp' := integral_mono ((law c).1.const_mul (exp (H c-h))) (((law a).1.const_mul s).add
      ((law b).1.const_mul u)) cmp
    change (∫ x in Ioi t,exp (H c-h)*P c x) ≤ ∫ x in Ioi t,(s*P a x+u*P b x) at cmp'
    rw [integral_const_mul,integral_add ((law a).1.const_mul s) ((law b).1.const_mul u),
      integral_const_mul,integral_const_mul,(law c).2,(law a).2,(law b).2,mul_one,mul_one,mul_one,
      sum,exp_le_one_iff] at cmp'
    exact sub_nonpos.mp cmp'
  have mono : Monotone (fun a => S a-a) := by
    intro a b le
    have u := cv.monotoneOn_deriv (fun x _ => (dh x).differentiableAt) (a := a) (b := b) trivial
      trivial le
    rwa [(dh a).deriv,(dh b).deriv] at u
  have strict : StrictMono S := fun a b ab => by
    have h := mono ab.le; dsimp only at h; linarith only [h,ab]
  have low : S 0<0 := by simpa [S] using neg_neg_of_pos (div_pos (fp 0 (-t)) (pos (-t)))
  have hi : 0≤S (-S 0) := by
    have h := mono (neg_nonneg.mpr low.le); change S 0-0≤S (-S 0)- -S 0 at h; linarith only [h]
  have cs : Continuous S := by
    have cf : Continuous (f 0) := by
      rw [show f 0=gaussianPDFReal 0 1 from rfl,gaussianPDFReal_def]; fun_prop
    have ff : Continuous (fun x => F x) := continuous_cdf_gaussianReal 0 (v := 1) one_ne_zero
    exact (continuous_const.mul continuous_id).sub ((cf.comp (continuous_const.sub
      continuous_id)).div (ff.comp (continuous_const.sub continuous_id)) (fun x => (pos _).ne'))
  obtain ⟨b,_,root⟩ := intermediate_value_Icc (neg_nonneg.mpr low.le) cs.continuousOn ⟨low.le,hi⟩
  have pb : 0<b := strict.lt_iff_lt.mp (root ▸ low)
  have gap a : G b+(a-b)^2/2≤G a := by
    let D := fun x => G x-(x-b)^2/2
    have d x : HasDerivAt D ((S x-x)-(S b-b)) x := by
      apply ((obj x).sub ((((hasDerivAt_id x).sub_const b).pow 2).div_const 2)).congr_deriv
      dsimp only [id_eq]; push_cast; rw [root]; ring
    have z : D b=G b := by simp [D]
    have down : AntitoneOn D (Iic b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic _)
        (fun x _ => (d x).continuousAt.continuousWithinAt)
        (fun x _ => (d x).differentiableAt.differentiableWithinAt)
      intro x h; rw [(d x).deriv]; apply sub_nonpos.mpr; rw [interior_Iic] at h; exact mono h.le
    have up : MonotoneOn D (Ici b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun x _ => (d x).continuousAt.continuousWithinAt)
        (fun x _ => (d x).differentiableAt.differentiableWithinAt)
      intro x h; rw [(d x).deriv]; apply sub_nonneg.mpr; rw [interior_Ici] at h; exact mono h.le
    have v : D b≤D a := by
      rcases le_total a b with le|le
      · exact down le le_rfl le
      · exact up le_rfl le le
    rw [z] at v; dsimp only [D] at v; linarith only [v]
  refine ⟨b,pb,sub_eq_zero.mp root,
    fun a => ⟨fun e => strict.injective ((sub_eq_zero.mpr e).trans root.symm),
    fun e => e ▸ sub_eq_zero.mp root⟩,fun a => by simpa only [logZ] using gap a,?_⟩
  intro a; constructor
  · intro e; have h := gap a; rw [←logZ,←logZ,e] at h; nlinarith only [h,sq_nonneg (a-b)]
  · rintro rfl; rfl

end MathlibExt.Probability
