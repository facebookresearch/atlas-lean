/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **Which saturated counts can come from a Poisson source with structural zeros?**
A source is active with probability $a>0$; when active it emits a Poisson count with
positive mean $-\log q$. A counter distinguishes zero, one, and at least two. Write $r$
for the positive fraction and $s$ for the singleton fraction. At fixed $0<r<1$, the exact
attainable range is $0<s\le -(1-r)\log(1-r)$. Every point in this range identifies both
the activity and the mean uniquely. Equality at the upper endpoint means that the source
is always active. In contrast, observing only the positive fraction leaves a continuum of
possible active-state zero probabilities $q\in(0,1-r]$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.12, p. 177 (Poisson count probabilities).
Proved here: the two-level inverse and the sharp singleton envelope with structural zeros.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_level_poisson_hurdle_range (r : ℝ) (hr : r ∈ Ioo 0 1) :
    let fits := fun (s : ℝ) (v : ℝ × ℝ) => v.1∈Ioc 0 1 ∧ v.2∈Ioo 0 1 ∧
      v.1*(1-v.2)=r ∧ v.1*negMulLog v.2=s
    (∀ q∈Ioo (0:ℝ) 1,(∃ a∈Ioc (0:ℝ) 1,a*(1-q)=r) ↔ q≤1-r) ∧
      ∀ s : ℝ,(0<s ∧ s≤negMulLog (1-r) ↔ ∃! v,fits s v) ∧
        ∀ v,fits s v → (0<s ∧ s≤negMulLog (1-r)) ∧ (v.1=1 ↔ s=negMulLog (1-r)) := by
  intro fits; let F := fun q : ℝ => r*(negMulLog q/(1-q))
  have dom : 0<1-r := sub_pos.mpr hr.2
  have lo : 1-r<1 := by linarith only [hr.1]
  have f0 : F 0=0 := by simp [F]
  have fend : F (1-r)=negMulLog (1-r) := by
    dsimp only [F]; rw [sub_sub_cancel]; field_simp [hr.1.ne']
  have mono : StrictMonoOn F (Icc 0 (1-r)) := by
    intro x hx y hy lt; dsimp only [F]; apply mul_lt_mul_of_pos_left _ hr.1
    rw [div_lt_div_iff₀ (by linarith only [hx.2,lo]) (by linarith only [hy.2,lo])]
    have key := strictConvexOn_mul_log.secant_strict_mono_aux1 (show x∈Ici (0:ℝ) from hx.1)
      (show (1:ℝ)∈Ici 0 by norm_num) lt (hy.2.trans_lt lo)
    rw [log_one,mul_zero,mul_zero,add_zero] at key; dsimp [negMulLog]; linarith only [key]
  have continuous : ContinuousOn F (Icc 0 (1-r)) := by
    apply continuousOn_const.mul; apply continuous_negMulLog.continuousOn.div
      (continuous_const.sub continuous_id).continuousOn
    intro x hx; change 1-x≠0; linarith only [hx.2,lo]
  have first q (hq : q∈Ioo (0:ℝ) 1) : (∃ a∈Ioc (0:ℝ) 1,a*(1-q)=r) ↔ q≤1-r := by
    have den := sub_pos.mpr hq.2; constructor
    · rintro ⟨a,ha,e⟩; linarith only [e,mul_le_mul_of_nonneg_right ha.2 den.le]
    · intro le; exact ⟨r/(1-q),⟨div_pos hr.1 den,(div_le_one den).mpr (by linarith only [le])⟩,
        div_mul_cancel₀ _ den.ne'⟩
  have rep {s : ℝ} {v : ℝ × ℝ} (h : fits s v) : v.2∈Ioc 0 (1-r) ∧ F v.2=s ∧ v.1=r/(1-v.2) := by
    obtain ⟨a,b,e,z⟩ := h; have ra := (eq_div_iff (sub_pos.mpr b.2).ne').mpr e
    refine ⟨⟨b.1,(first _ b).mp ⟨_,a,e⟩⟩,?_,ra⟩; dsimp only [F]; rw [←z,ra]; ring
  refine ⟨first,?_⟩; intro s; constructor
  · constructor
    · rintro ⟨sp,sh⟩
      have image := intermediate_value_Icc dom.le continuous
      obtain ⟨q,hq,eq⟩ := image (show s∈Icc (F 0) (F (1-r)) by rw [f0,fend]; exact ⟨sp.le,sh⟩)
      have qp : 0<q := lt_of_le_of_ne hq.1 (by intro z; rw [←z,f0] at eq; linarith)
      have positive := sub_pos.mpr (hq.2.trans_lt lo)
      have frac := (div_le_one positive).mpr (by linarith only [hq.2] : r≤1-q)
      refine ⟨(r/(1-q),q),⟨⟨div_pos hr.1 positive,frac⟩,
        ⟨qp,hq.2.trans_lt lo⟩,div_mul_cancel₀ _ positive.ne',?_⟩,?_⟩
      · change r/(1-q)*negMulLog q=s; rw [←eq]; dsimp only [F]; ring
      · intro v h; have hv := rep h
        have same := mono.injOn ⟨hv.1.1.le,hv.1.2⟩ hq (hv.2.1.trans eq.symm)
        exact Prod.ext (by rw [hv.2.2,same]) same
    · rintro ⟨v,h,_⟩; have hv := rep h; rw [←hv.2.1,←f0,←fend]
      exact ⟨mono ⟨le_rfl,dom.le⟩ ⟨hv.1.1.le,hv.1.2⟩ hv.1.1,
        mono.monotoneOn ⟨hv.1.1.le,hv.1.2⟩ ⟨dom.le,le_rfl⟩ hv.1.2⟩
  · intro v h; have hv := rep h
    refine ⟨?_,?_⟩
    · rw [←hv.2.1,←f0,←fend]
      exact ⟨mono ⟨le_rfl,dom.le⟩ ⟨hv.1.1.le,hv.1.2⟩ hv.1.1,
        mono.monotoneOn ⟨hv.1.1.le,hv.1.2⟩ ⟨dom.le,le_rfl⟩ hv.1.2⟩
    constructor
    · intro e; have hq : v.2=1-r := by have z := h.2.2.1; rw [e,one_mul] at z; linarith
      rw [←hv.2.1,hq,fend]
    · intro e
      have z := mono.injOn ⟨hv.1.1.le,hv.1.2⟩ ⟨dom.le,le_rfl⟩ (hv.2.1.trans (e.trans fend.symm))
      rw [hv.2.2,z,sub_sub_cancel,div_self hr.1.ne']

end InformationTheory
