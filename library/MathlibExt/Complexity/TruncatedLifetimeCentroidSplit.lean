/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Unique least-squares split of a lifetime below a finite deadline.**
A unit-rate exponential lifetime is known to lie below $T>0$. Report which side of
an interior threshold contains it, using the corresponding conditional mean to predict
the time. With $P(x)=1-e^{-x}$ and $A(x)=1-(1+x)e^{-x}$, minimizing prediction error
maximizes the sum of the two squared bin first moments divided by their bin masses.
The unique optimum solves $x=m(x)+m(T-x)$, where $m(z)=1-z/(e^z-1)$. The objective
strictly increases before that split and strictly decreases afterwards.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.8, p. 236, asks for a coordinate-mean decomposition in a
finite product space. The unique two-bin centroid split of an exponential lifetime known to be
below a finite deadline is proved here. -/
theorem truncated_lifetime_centroid_split (T : ℝ) (pT : 0 < T) :
    let J := Set.Ioo 0 T
    let m := fun z : ℝ => 1-z/(exp z-1)
    let P := fun z : ℝ => 1-exp (-z)
    let A := fun z : ℝ => 1-(1+z)*exp (-z)
    let F := fun z => (A z)^2/P z+(A T-A z)^2/(P T-P z)
    ∃ x∈J,(∀ y∈J,y=m y+m (T-y) ↔ y=x) ∧ (∀ y∈J,F y≤F x ∧ (F y=F x ↔ y=x)) := by
  intro J m P A F
  let d := fun z : ℝ => ((z-1)*exp z+1)/(exp z-1)^2
  have ep z (h : 0<z) : 0<exp z-1 := sub_pos.mpr (one_lt_exp_iff.mpr h)
  have em z (hz : 0<z) : 1-z<exp (-z) := by linarith only [add_one_lt_exp (neg_ne_zero.mpr hz.ne')]
  have left z (hz : 0<z) : (1-z)*exp z<1 := by
    have v := mul_lt_mul_of_pos_right (em z hz) (exp_pos z)
    rwa [exp_neg,mul_comm (exp z)⁻¹, mul_inv_cancel₀ (exp_pos z).ne'] at v
  have bounds z (hz : 0<z) : 0<m z ∧ m z<z := by
    have ez := ep z hz; dsimp only [m]; constructor
    · apply sub_pos.mpr; apply (div_lt_one ez).mpr; linarith only [add_one_lt_exp hz.ne']
    · have v : 1-z<z/(exp z-1) := (lt_div_iff₀ ez).mpr (by linarith only [left z hz]); linarith
  have db z (hz : 0<z) : 0<d z ∧ d z<1 := by
    have e := ep z hz; constructor
    · apply div_pos _ (sq_pos_of_pos e); linarith only [left z hz]
    · apply (div_lt_one (sq_pos_of_pos e)).mpr
      nlinarith only [mul_lt_mul_of_pos_right (add_one_lt_exp hz.ne') (exp_pos z)]
  have md z (hz : 0<z) : HasDerivAt m (d z) z := by
    have u := ((hasDerivAt_id z).div ((hasDerivAt_exp z).sub_const 1) (ep z hz).ne').const_sub 1
    convert u using 1 <;> first | rfl | (dsimp [d]; ring)
  have inc : StrictMonoOn m (Ioi 0) := strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun z h => (md z h).continuousAt.continuousWithinAt) (fun z h => by
      have pz := interior_subset h; rw [(md z pz).deriv]; exact (db z pz).1)
  let G := fun z => z-m z-m (T-z)
  have gd z (hz : z∈J) : HasDerivAt G (1-d z+d (T-z)) z := by
    have u := ((hasDerivAt_id z).sub (md z hz.1)).sub ((md (T-z) (sub_pos.mpr hz.2)).comp z
      ((hasDerivAt_id z).const_sub T)); convert u using 1 <;> first | rfl | ring
  have gc : ContinuousOn G J := fun z hz => (gd z hz).continuousAt.continuousWithinAt
  have strict : StrictMonoOn G J := strictMonoOn_of_deriv_pos (convex_Ioo 0 T) gc (fun z hz => by
    have h := interior_subset hz; rw [(gd z h).deriv]
    linarith only [(db z h.1).2,(db (T-z) (sub_pos.mpr h.2)).1])
  let l := min (T/4) (m (T/2)/2); let delta := min (T/4) ((T-m T)/4); let h := T-delta
  have bl := bounds (T/2) (by linarith); have bt := bounds T pT
  have pl : 0<l := lt_min (by linarith) (by linarith only [bl.1])
  have pd : 0<delta := lt_min (by linarith) (by linarith only [bt.2])
  have l4 : l≤T/4 := min_le_left ..; have d4 : delta≤T/4 := min_le_left ..
  have hJ : h∈J := ⟨by dsimp only [h]; linarith,by dsimp only [h]; linarith⟩
  have low : G l<0 := by
    have v := inc.monotoneOn (show T/2∈Ioi 0 by exact half_pos pT)
      (show T-l∈Ioi 0 by change 0<T-l; linarith) (by linarith : T/2≤T-l)
    dsimp only [G]; linarith only [min_le_right (T/4) (m (T/2)/2),v,(bounds l pl).1,bl.1]
  have high : 0<G h := by
    have v := inc (show h∈Ioi 0 from hJ.1) (show T∈Ioi 0 from pT) hJ.2
    dsimp only [G,h] at *; rw [show T-(T-delta)=delta by ring]
    linarith only [min_le_right (T/4) ((T-m T)/4),v,(bounds delta pd).2,bt.2]
  have lh : l≤h := by dsimp only [h]; linarith
  have sub : Icc l h⊆J := fun z hz => ⟨pl.trans_le hz.1,hz.2.trans_lt hJ.2⟩
  obtain ⟨x,hx,zero⟩ := intermediate_value_Icc lh (gc.mono sub) ⟨low.le,high.le⟩; have xJ := sub hx
  have eqc z (hz : 0<z) : A z/P z=m z := by
    dsimp only [P,A,m]; rw [exp_neg]; field_simp [(exp_pos z).ne',(ep z hz).ne']; ring
  have pr z (hz : 0<z) : 0<P z := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))
  have diff z (hz : z∈J) : P T-P z=exp (-z)*P (T-z) := by
    dsimp only [P]; rw [show -(T-z)= -T+z by ring,exp_add,exp_neg z]
    field_simp [(exp_pos z).ne']; ring
  have qr z (hz : z∈J) : 0<P T-P z := diff z hz ▸ mul_pos (exp_pos _) (pr _ (sub_pos.mpr hz.2))
  have right z (hz : z∈J) : (A T-A z)/(P T-P z)=z+m (T-z) := by
    rw [diff z hz,←eqc (T-z) (sub_pos.mpr hz.2)]
    apply (div_eq_iff (mul_pos (exp_pos _) (pr _ (sub_pos.mpr hz.2))).ne').mpr
    field_simp [(pr _ (sub_pos.mpr hz.2)).ne']; dsimp only [A,P]
    rw [show -(T-z)= -T+z by ring,exp_add,exp_neg z]
    field_simp [(exp_pos z).ne']; ring
  have der z (hz : z∈J) : HasDerivAt F ((exp (-z))*(z+m (T-z)-m z)*(-G z)) z := by
    have ex : HasDerivAt (fun y : ℝ => exp (-y)) (-exp (-z)) z := by
      simpa using (hasDerivAt_id z).neg.exp
    have p : HasDerivAt P (exp (-z)) z := by simpa [P] using ex.const_sub 1
    have num : HasDerivAt A (z*exp (-z)) z := by
      convert (((hasDerivAt_id z).const_add 1).mul ex).const_sub 1 using 1 <;>
        first | rfl | (simp only [id_eq]; ring)
    have u := ((num.pow 2).div p (pr z hz.1).ne').add (((num.const_sub (A T)).pow 2).div
      (p.const_sub (P T)) (qr z hz).ne')
    convert u using 1
    dsimp only [G]; rw [show -(z-m z-m (T-z))=(z+m (T-z))+m z-2*z by ring,
      ←right z hz,←eqc z hz.1]; simp only [Nat.cast_ofNat,Pi.pow_apply]
    field_simp [(pr z hz.1).ne',(qr z hz).ne']; ring
  have gap z (hz : z∈J) : 0<z+m (T-z)-m z := by
    linarith only [(bounds z hz.1).2,(bounds (T-z) (sub_pos.mpr hz.2)).1]
  have fc : ContinuousOn F J := fun z hz => (der z hz).continuousAt.continuousWithinAt
  have lc : Ioc 0 x⊆J := fun z hz => ⟨hz.1,hz.2.trans_lt xJ.2⟩
  have rc : Ico x T⊆J := fun z hz => ⟨xJ.1.trans_le hz.1,hz.2⟩
  have rising := strictMonoOn_of_deriv_pos (convex_Ioc 0 x) (fc.mono lc) (fun z hz => by
    rw [interior_Ioc] at hz; have zj : z∈J := ⟨hz.1,hz.2.trans xJ.2⟩
    rw [(der z zj).deriv]; exact mul_pos (mul_pos (exp_pos _) (gap z zj))
      (neg_pos.mpr ((strict zj xJ hz.2).trans_eq zero)))
  have falling := strictAntiOn_of_deriv_neg (convex_Ico x T) (fc.mono rc) (fun z hz => by
    rw [interior_Ico] at hz; have zj : z∈J := ⟨xJ.1.trans hz.1,hz.2⟩
    rw [(der z zj).deriv]; exact mul_neg_of_pos_of_neg (mul_pos (exp_pos _) (gap z zj))
      (neg_neg_of_pos (zero ▸ strict xJ zj hz.1)))
  refine ⟨x,xJ,fun y hy => ⟨fun e => strict.injOn hy xJ (by
    dsimp only [G] at zero ⊢; linarith only [zero,e]),fun e => ?_⟩,?_⟩
  · subst y; dsimp only [G] at zero; linarith only [zero]
  · intro y hy; rcases lt_trichotomy y x with l|rfl|h
    · have v := rising ⟨hy.1,l.le⟩ ⟨xJ.1,le_rfl⟩ l; exact ⟨v.le,iff_of_false v.ne l.ne⟩
    · simp
    · have v := falling ⟨le_rfl,xJ.2⟩ ⟨h.le,hy.2⟩ h; exact ⟨v.le,iff_of_false v.ne h.ne'⟩

end MathlibExt.Probability
