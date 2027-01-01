/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Doubling a short-lead promotion window separates the clock speed from the promotion rate.**
Two independent exponential clocks qualify in race order, with known fast-to-slow rate
ratio $r>1$. If the lead is within the reporting window, promote the runner-up with an
unknown probability in $(0,1]$, and otherwise keep the original order. Measure the drop in
the faster clock's winner share relative to no promotion, multiplied by $1+r$. At window
length one, let the drop equal $H(L)$ for $L>0$; assume a slow rate at most $U\ge L$.
Then its rate belongs exactly to $[L,U]$, with a unique promotion probability at each rate.
At doubled window length the drop fills the closed interval from $H(L)H(2U)/H(U)$ to
$H(2L)$, in strictly decreasing order of the rate. Here $H(x)=r(1-e^{-x})-1+e^{-rx}$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent product sampling. The
short-lead race calibration and its scale test are derived here. -/
theorem short_lead_promotion_windows (r L U : ℝ) (hr : 1 < r) (pL : 0 < L) (LU : L ≤ U) :
    let H := fun x : ℝ => r*(1-exp (-x))-(1-exp (-r*x))
    let R := fun x : ℝ => H (2*x)/H x
    let fit := fun s w : ℝ => 0<s ∧ s≤U ∧ w∈Ioc (0:ℝ) 1 ∧ w*H s=H L
    (∀ s,(∃ w,fit s w) ↔ s∈Icc L U) ∧ StrictAntiOn R (Icc L U) ∧
      ∀ z : ℝ,(∃! s,s∈Icc L U ∧ ∃ w,fit s w ∧ w*H (2*s)=z) ↔
        z∈Icc (H L*R U) (H (2*L)) := by
  intro H R fit; have pr : 0<r := by linarith
  let D := fun x : ℝ => r*(exp (-x)-exp (-r*x))
  have ed (c x : ℝ) : HasDerivAt (fun z : ℝ => exp (c*z)) (c*exp (c*x)) x := by
    convert (Real.hasDerivAt_exp (c*x)).comp x ((hasDerivAt_id x).const_mul c) using 1 <;>
      simp [Function.comp_def,mul_comm]
  have der x : HasDerivAt H (D x) x := by
    have v := (((ed (-1) x).const_sub 1).const_mul r).sub ((ed (-r) x).const_sub 1)
    convert v using 1
    · funext z; simp [H]
    · dsimp only [D]; simp only [neg_one_mul]; ring
  have pd x (px : 0<x) : 0<D x := mul_pos pr (sub_pos.mpr (Real.exp_lt_exp.mpr
    (by nlinarith only [mul_pos (sub_pos.mpr hr) px])))
  have cont : Continuous H := by dsimp only [H]; fun_prop
  have zero : H 0=0 := by simp [H]
  have inc : StrictMonoOn H (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) cont.continuousOn
    rw [interior_Ici]; intro x hx; rw [(der x).deriv]; exact pd x hx
  have hp x (px : 0<x) : 0<H x := zero ▸ inc (show (0:ℝ)∈Ici 0 from le_rfl) px.le px
  let f := fun x : ℝ => H (2*x); let K := fun x : ℝ => 2*(exp (-x)+exp (-r*x))
  have df x : HasDerivAt f (K x*D x) x := by
    have e := (der (2*x)).comp x ((hasDerivAt_id x).const_mul 2)
    change HasDerivAt (H ∘ (fun z : ℝ => 2*z)) _ x
    convert e using 1
    change K x*D x=D (2*x)*(2*1)
    dsimp only [D,K]; rw [show -(2*x)= -x+-x by ring,show -r*(2*x)= -r*x+-r*x by ring,
      Real.exp_add,Real.exp_add]; ring
  have dec : StrictAnti K := by
    intro a b ab; apply mul_lt_mul_of_pos_left _ (by norm_num)
    exact add_lt_add (Real.exp_lt_exp.mpr (neg_lt_neg ab)) (Real.exp_lt_exp.mpr
      (by nlinarith only [mul_pos pr (sub_pos.mpr ab)]))
  have anti : StrictAntiOn R (Icc L U) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((by dsimp [f,H]; fun_prop : Continuous f).continuousOn.div
      cont.continuousOn (fun x hx => (hp x (pL.trans_le hx.1)).ne'))
    rw [interior_Icc]; intro x hx; have px := pL.trans hx.1
    obtain ⟨c,hc,m⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f _ px
      (by dsimp [f,H]; fun_prop) (fun z _ => df z) H _ cont.continuousOn (fun z _ => der z)
    rw [zero,show f 0=0 by simpa [f] using zero,sub_zero,sub_zero] at m
    have factor : H x*K c=f x := by apply mul_right_cancel₀ (pd c hc.1).ne'; linear_combination m
    rw [((df x).div (der x) (hp x px).ne').deriv]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (hp x px))
    rw [←factor]; nlinarith only [mul_pos (mul_pos (pd x px) (hp x px)) (sub_pos.mpr (dec hc.2))]
  have exactFit s w : fit s w ↔ s∈Icc L U ∧ w=H L/H s := by
    constructor
    · rintro ⟨ps,su,pw,e⟩; refine ⟨⟨?_,su⟩,(eq_div_iff (hp s ps).ne').mpr e⟩
      by_contra! sl; have le := mul_le_of_le_one_left (hp s ps).le pw.2
      linarith only [le,e,inc ps.le pL.le sl]
    · rintro ⟨box,rfl⟩; have ps := pL.trans_le box.1
      exact ⟨ps,box.2,⟨div_pos (hp L pL) (hp s ps),(div_le_one (hp s ps)).mpr
        (inc.monotoneOn pL.le ps.le box.1)⟩,div_mul_cancel₀ _ (hp s ps).ne'⟩
  let F := fun x => H L*R x
  have cf : ContinuousOn F (Icc L U) := continuousOn_const.mul
    ((by dsimp [f,H]; fun_prop : Continuous f).continuousOn.div cont.continuousOn
      (fun x hx => (hp x (pL.trans_le hx.1)).ne'))
  have fdec : StrictAntiOn F (Icc L U) := fun x hx y hy xy =>
    mul_lt_mul_of_pos_left (anti hx hy xy) (hp L pL)
  have fL : F L=H (2*L) := by dsimp only [F,R]; field_simp [(hp L pL).ne']
  have read s w (e : fit s w) : w*H (2*s)=F s := by rw [(exactFit s w).mp e |>.2]; dsimp [F,R]; ring
  refine ⟨fun s => ⟨fun ⟨w,h⟩ => ((exactFit _ _).mp h).1,
    fun hs => ⟨_,(exactFit _ _).mpr ⟨hs,rfl⟩⟩⟩,anti,?_⟩
  intro z; constructor
  · rintro ⟨s,⟨box,w,ef,eq⟩,_⟩; rw [read _ _ ef] at eq; rw [←eq,←fL]
    exact ⟨fdec.antitoneOn box ⟨LU,le_rfl⟩ box.2,fdec.antitoneOn ⟨le_rfl,LU⟩ box box.1⟩
  · intro hz; rw [←fL] at hz; obtain ⟨s,hs,e⟩ := intermediate_value_Icc' LU cf hz
    have wf := (exactFit s _).mpr ⟨hs,rfl⟩
    exact ⟨s,⟨hs,_,wf,(read _ _ wf).trans e⟩,fun y ⟨hy,w,hw,ez⟩ =>
      fdec.injOn hy hs (((read _ _ hw).symm.trans ez).trans e.symm)⟩

end MathlibExt.Probability
