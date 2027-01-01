/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set MeasureTheory

/-- **All optimal fixed-width distance windows identify quantiles modulo an odd change of rank.**
For each law assume the log-odds quantile is an order isomorphism from $\mathbb R$ onto
$\mathbb R$, and consider widths $w\ge 0$. Parameterize quantiles by log odds, so opposite real
ranks have complementary cumulative probabilities. At width $w$ minimize the expected difference
between the distance to the
window with left end $l$ and the distance to the window with left end zero. Minimizing
ordinary expected distance is equivalent when the first moment is finite. The relative loss
is the integral below: moving the interval adds the left-tail probability and subtracts the
right-tail probability. Each width has a unique optimum. Two laws have the same optimum at
every width if and only if
the change of log-odds rank between their quantile curves is odd.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 11.57, p. 352, introduces distance from a real interval. The
information contained in every fixed-width optimum for expected distance is characterized here. -/
theorem equal_tail_window_gauge (Q R : ℝ ≃o ℝ) :
    let p := fun t : ℝ => 1/(1+exp (-t)); let F := fun (q : ℝ ≃o ℝ) x => p (q.symm x)
    let g := fun q w x => F q x+F q (x+w)-1
    let C := fun q w l => ∫ t in (0:ℝ)..l,g q w t
    let best := fun q w l => ∀ x : ℝ,C q w l≤C q w x
    (∀ w ≥ 0,∃! l,best Q w l) ∧
      ((∀ w ≥ 0,∀ l,best Q w l ↔ best R w l) ↔ ∀ t,R.symm (Q (-t))= -R.symm (Q t)) := by
  intro p F g C best
  have mono : StrictMono p := by
    intro x y h; apply one_div_lt_one_div_of_lt (by positivity : 0<1+exp (-y))
    exact add_lt_add_right (exp_lt_exp.mpr (neg_lt_neg h)) _
  have flip t : p (-t)=1-p t := by
    dsimp only [p]; rw [neg_neg,exp_neg]; have := exp_pos t; field_simp; ring
  have cp : Continuous p :=
    continuous_const.div (continuous_const.add (Real.continuous_exp.comp continuous_neg))
    (fun t => (add_pos one_pos (exp_pos (-t))).ne')
  have cont (q : ℝ ≃o ℝ) w : Continuous (g q w) := by
    have h := cp.comp q.symm.continuous
    exact (h.add (h.comp (continuous_id.add continuous_const))).sub continuous_const
  have strict (q : ℝ ≃o ℝ) w : StrictMono (g q w) := by
    intro x y h; dsimp only [g,F]; apply sub_lt_sub_right
    exact add_lt_add (mono (q.symm.strictMono h)) (mono (q.symm.strictMono (add_lt_add_left h w)))
  have deriv q w l : HasDerivAt (C q w) (g q w l) l :=
    intervalIntegral.integral_hasDerivAt_right ((cont q w).intervalIntegrable ..)
      (cont q w).stronglyMeasurable.stronglyMeasurableAtFilter (cont q w).continuousAt
  have char (q : ℝ ≃o ℝ) w l : best q w l ↔ q.symm (l+w)= -q.symm l := by
    have iff : g q w l=0 ↔ q.symm (l+w)= -q.symm l := by
      constructor
      · intro e; apply mono.injective; rw [flip]; change p (q.symm l)+p (q.symm (l+w))-1=0 at e
        linarith only [e]
      · intro e; dsimp only [g,F]; rw [e,flip]; ring
    refine Iff.trans ?_ iff; constructor
    · intro h; have extr : IsLocalMin (C q w) l := Filter.Eventually.of_forall h
      exact (deriv q w l).deriv.symm.trans extr.deriv_eq_zero
    · intro root; have cc : Continuous (C q w) := continuous_iff_continuousAt.mpr
        fun t => (deriv q w t).continuousAt
      have down : StrictAntiOn (C q w) (Iic l) := by
        apply strictAntiOn_of_deriv_neg (convex_Iic _) cc.continuousOn; intro x hx
        rw [interior_Iic] at hx; rw [(deriv q w x).deriv]; exact ((strict q w) hx).trans_eq root
      have up : StrictMonoOn (C q w) (Ici l) := by
        apply strictMonoOn_of_deriv_pos (convex_Ici _) cc.continuousOn; intro x hx
        rw [interior_Ici] at hx; rw [(deriv q w x).deriv]; exact root ▸ (strict q w) hx
      intro x; rcases le_total x l with left|right
      · exact down.antitoneOn left (show l∈Iic l from le_rfl) left
      · exact up.monotoneOn (show l∈Ici l from le_rfl) right right
  constructor
  · intro w hw; let z := Q 0; have zero : F Q z=1/2 := by simp [F,p,z]; norm_num
    have m := mono.comp Q.symm.strictMono
    have lo : g Q w (z-w)≤0 := by
      dsimp only [g]; rw [sub_add_cancel,zero]; have u : F Q (z-w)≤F Q z := m.monotone (by linarith)
      linarith only [u,zero]
    have hi : 0≤g Q w z := by
      dsimp only [g]; rw [zero]; have u : F Q z≤F Q (z+w) := m.monotone (by linarith)
      linarith only [u,zero]
    obtain ⟨l,_,root⟩ := intermediate_value_Icc (show z-w≤z by linarith)
      (cont Q w).continuousOn ⟨lo,hi⟩
    have link t : best Q w t ↔ g Q w t=0 := by
      rw [char]; dsimp only [g,F]; constructor
      · intro e; rw [e,flip]; ring
      · intro e; apply mono.injective; rw [flip]; linarith only [e]
    exact ⟨l,(link l).mpr root,fun t e => (strict Q w).injective (((link t).mp e).trans root.symm)⟩
  · constructor
    · intro h
      have matchR t (ht : t≤0) : R.symm (Q (-t))= -R.symm (Q t) := by
        let w := Q (-t)-Q t; have hw : 0≤w := sub_nonneg.mpr (Q.monotone (by linarith only [ht]))
        have eq : Q t+w=Q (-t) := by dsimp [w]; ring
        have u : best Q w (Q t) := (char ..).mpr (by rw [eq]; simp)
        have z := (char ..).mp ((h w hw (Q t)).mp u); rwa [eq] at z
      intro t; rcases le_total t 0 with l|r; · exact matchR t l
      have z := matchR (-t) (neg_nonpos.mpr r); rw [neg_neg] at z; linarith only [z]
    · intro odd w _ l; rw [char,char]; have z := odd (Q.symm l); rw [Q.apply_symm_apply] at z
      constructor
      · intro e; rw [←z,←e,Q.apply_symm_apply]
      · intro e; rw [←z] at e; have h := R.symm.injective e; rw [h,Q.symm_apply_apply]

end MathlibExt.Probability
