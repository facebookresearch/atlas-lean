/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **A follow-up exponential inspection has a universal optimal waiting gap.**
Inspect a unit-rate exponential lifetime at time $t>0$ and, only if still alive, at time
$t+s$. Write $J(t)=t^2/(e^t-1)$ for the one-inspection log-rate information. The three
observable outcomes have information $J(t)+e^{-t}J(s)$. Hence the best follow-up gap is
independent of the initial inspection time. It is the unique root in $(1,2)$ of
$2(1-e^{-s})=s$. If inspecting a survivor costs $c$ units of information, the optimized
follow-up is strictly worthwhile exactly for $c<J(s)$ at that root.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330 (exponential rates).
Proved here: the sequential three-outcome information and the optimal conditional gap.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem survival_followup_information :
    let J := fun x : ℝ => x^2/(exp x-1)
    let T := fun t s : ℝ => let p := exp (-t); let q := exp (-s)
      (t*p)^2/(1-p)+(p*(-t*(1-q)+s*q))^2/(p*(1-q))+(p*q*(t+s))^2/(p*q)
    (∀ t>0,∀ s>0,T t s=J t+exp (-t)*J s) ∧
      ∃ b∈Ioo (1:ℝ) 2,2*(1-exp (-b))=b ∧ ∀ t>0,∀ s>0,T t s≤T t b ∧
        (T t s=T t b ↔ s=b) ∧ ∀ c : ℝ,J t<T t b-c*exp (-t) ↔ c<J b := by
  intro J T
  have form x (xp : 0<x) : J x=x^2*exp (-x)/(1-exp (-x)) := by
    dsimp only [J]; rw [exp_neg]; have z := one_lt_exp_iff.mpr xp
    have eq : 1-(exp x)⁻¹=(exp x-1)/exp x := by field_simp
    rw [eq]; field_simp [(sub_pos.mpr z).ne']
  have info t (tp : 0<t) s (sp : 0<s) : T t s=J t+exp (-t)*J s := by
    rw [form t tp,form s sp]; dsimp only [T]; let p := exp (-t); let q := exp (-s)
    have a : 0<p := exp_pos _; have b : 0<q := exp_pos _
    have u : p<1 := exp_lt_one_iff.mpr (by linarith only [tp])
    have v : q<1 := exp_lt_one_iff.mpr (by linarith only [sp])
    change (t*p)^2/(1-p)+(p*(-t*(1-q)+s*q))^2/(p*(1-q))+(p*q*(t+s))^2/(p*q)=_
    change _=t^2*p/(1-p)+p*(s^2*q/(1-q))
    field_simp [(sub_pos.mpr u).ne',(sub_pos.mpr v).ne',a.ne',b.ne']; ring
  let K := fun x : ℝ => (2-x)*exp x-2
  have der x : HasDerivAt K ((1-x)*exp x) x := by
    convert ((((hasDerivAt_id x).const_sub 2).mul (hasDerivAt_exp x)).sub_const 2) using 1 <;>
      first | rfl | simp; ring
  have cont := fun x => (der x).continuousAt
  have left : StrictMonoOn K (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x _ => (cont x).continuousWithinAt)
    intro x hx; rw [interior_Icc] at hx; rw [(der x).deriv]
    exact mul_pos (sub_pos.mpr hx.2) (exp_pos _)
  have right : StrictAntiOn K (Ici 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun x _ => (cont x).continuousWithinAt)
    intro x hx; rw [interior_Ici] at hx; rw [(der x).deriv]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hx) (exp_pos _)
  have a0 : K 0=0 := by norm_num [K]
  have a1 : 0<K 1 := by
    simpa only [a0] using left ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_lt_one
  have a2 : K 2= -2 := by norm_num [K]
  have range := intermediate_value_Icc' (by norm_num : (1:ℝ)≤2) (f:=K) (by dsimp only [K]; fun_prop)
  obtain ⟨b,hb,zero⟩ := range (show (0:ℝ)∈Icc (K 2) (K 1) from ⟨by rw [a2]; norm_num,a1.le⟩)
  have bl : 1<b := lt_of_le_of_ne hb.1 (by rintro rfl; linarith only [a1,zero])
  have bu : b<2 := lt_of_le_of_ne hb.2 (by rintro rfl; linarith only [a2,zero])
  have jb x (p : 0<x) : HasDerivAt J (x*K x/(exp x-1)^2) x := by
    convert ((hasDerivAt_id x).pow 2).div ((hasDerivAt_exp x).sub_const 1)
      (sub_pos.mpr (one_lt_exp_iff.mpr p)).ne' using 1
    · rfl
    · simp [K]; ring
  have bp := zero_lt_one.trans bl
  have inc : StrictMonoOn J (Ioc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      (fun x h => (jb x h.1).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Ioc] at hx; rw [(jb x hx.1).deriv]
    apply div_pos (mul_pos hx.1 _) (sq_pos_of_pos (sub_pos.mpr (one_lt_exp_iff.mpr hx.1)))
    by_cases h : x≤1
    · rw [←a0]; exact left ⟨le_rfl,zero_le_one⟩ ⟨hx.1.le,h⟩ hx.1
    · rw [←zero]; exact right (show x∈Ici 1 from (le_of_not_ge h)) bl.le hx.2
  have dec : StrictAntiOn J (Ici b) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun x h => (jb x (bp.trans_le h)).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Ici] at hx; have xp := bp.trans hx; rw [(jb x xp).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg xp
      (zero ▸ right bl.le (bl.le.trans hx.le) hx))
      (sq_pos_of_pos (sub_pos.mpr (one_lt_exp_iff.mpr xp)))
  have eq : 2*(1-exp (-b))=b := by
    dsimp only [K] at zero; rw [exp_neg]; field_simp; linarith only [zero]
  refine ⟨info,b,⟨bl,bu⟩,eq,?_⟩; intro t tp s sp; rw [info _ tp _ sp,info _ tp _ bp]
  have best : J s≤J b ∧ (J s=J b ↔ s=b) := by
    rcases lt_trichotomy s b with lt|rfl|gt
    · have e := inc ⟨sp,lt.le⟩ ⟨bp,le_rfl⟩ lt; exact ⟨e.le,iff_of_false e.ne lt.ne⟩
    · simp
    · have e := dec le_rfl gt.le gt; exact ⟨e.le,iff_of_false e.ne gt.ne'⟩
  have pos := exp_pos (-t)
  refine ⟨by linarith only [mul_le_mul_of_nonneg_left best.1 pos.le],?_,?_⟩
  · rw [add_right_inj,mul_right_inj' pos.ne']; exact best.2
  · intro c; constructor <;> intro h
    · exact lt_of_mul_lt_mul_left (a:=exp (-t)) (by linarith only [h]) pos.le
    · linarith only [mul_lt_mul_of_pos_left h pos]

end InformationTheory
