/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **Counting occupied windows loses rate information exactly when the exposures differ.**
Two independent Poisson windows of lengths $a,b>0$ report whether each saw an event. A
counter that retains just the number of occupied windows merges the two singleton outcomes.
At every positive rate, the information loss equals their harmonic product weight times the
squared difference of $a/(1-e^{-ar})$ and $b/(1-e^{-br})$. It is strictly positive unless
the two exposures match. The empty and doubly occupied outcomes contribute no loss.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercises I.17, p. 178 (Poisson samples), and I.46, p. 184 (information loss).
Proved here: exact loss and equality case for forgetting the occupied window's label.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem unlabelled_window_occupancy_information (a b r : ℝ) (ap : 0 < a) (bp : 0 < b)
    (rp : 0 < r) :
    let E := fun x t : ℝ => exp (-x*t)
    let P := fun t : ℝ => (1-E a t)*E b t; let Q := fun t : ℝ => E a t*(1-E b t)
    let F := fun f : ℝ → ℝ => (deriv f r)^2/f r
    let C := F (fun t => E a t*E b t)+F (fun t => (1-E a t)*(1-E b t))
    let full := C+F P+F Q; let count := C+F (fun t => P t+Q t)
    let s := fun x : ℝ => x/(1-E x r)
    full-count=P r*Q r/(P r+Q r)*(s a-s b)^2 ∧ count≤full ∧
      (count=full ↔ a=b) ∧ (count<full ↔ a≠b) := by
  intro E P Q F C full count s
  have de x t : HasDerivAt (E x) (-x*E x t) t := by
    convert ((hasDerivAt_id t).const_mul (-x)).exp using 1 <;> first | rfl | simp [E]; ring
  have less x (xp : 0<x) : E x r<1 :=
    exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr xp) rp)
  have pa : 0<1-E a r := sub_pos.mpr (less a ap); have pb : 0<1-E b r := sub_pos.mpr (less b bp)
  have ep x : 0<E x r := exp_pos _
  have pp : 0<P r := mul_pos pa (ep b); have qp : 0<Q r := mul_pos (ep a) pb
  have dP := ((de a r).const_sub 1).mul (de b r); have dQ := (de a r).mul ((de b r).const_sub 1)
  have derP : HasDerivAt P (a*E a r*E b r+(1-E a r)*(-b*E b r)) r := by convert dP using 1; ring
  have derQ : HasDerivAt Q ((-a*E a r)*(1-E b r)+E a r*(b*E b r)) r := by
    convert dQ using 1; ring
  have score : deriv P r/P r-deriv Q r/Q r=s a-s b := by
    rw [derP.deriv,derQ.deriv]; dsimp only [P,Q,s]
    field_simp [pa.ne',pb.ne',(ep a).ne',(ep b).ne']; ring
  have combined : deriv (fun t => P t+Q t) r=deriv P r+deriv Q r := by
    rw [derP.deriv,derQ.deriv]; exact (derP.add derQ).deriv
  have w := div_pos (mul_pos pp qp) (add_pos pp qp)
  have lossId : full-count=P r*Q r/(P r+Q r)*(s a-s b)^2 := by
    dsimp only [full,count,F]; rw [combined,←score]; field_simp [(add_pos pp qp).ne']; ring
  have dg x (xp : 0<x) : HasDerivAt s ((1-E x r*(1+x*r))/(1-E x r)^2) x := by
    have ray : HasDerivAt (fun y : ℝ => E y r) (-r*E x r) x := by
      convert ((hasDerivAt_id x).const_mul (-r)).exp using 1
      · funext y; dsimp only [E,id]; congr 1; ring
      · dsimp only [E,id]; rw [show -x*r= -r*x by ring]; ring
    convert (hasDerivAt_id x).div (ray.const_sub 1) (sub_pos.mpr (less x xp)).ne' using 1 <;>
      first | rfl | simp; ring
  have mono : StrictMonoOn s (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
      (fun x hx => (dg x hx).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Ioi] at hx; rw [(dg x hx).deriv]
    apply div_pos _ (sq_pos_of_pos (sub_pos.mpr (less x hx)))
    have bound := add_one_lt_exp (mul_pos hx rp).ne'
    dsimp only [E]; rw [neg_mul,exp_neg,inv_mul_eq_div]; apply sub_pos.mpr
    rw [div_lt_one (exp_pos _)]; linarith only [bound]
  have nn : 0≤full-count := lossId ▸ mul_nonneg w.le (sq_nonneg _)
  have eq : count=full ↔ a=b := by
    constructor
    · intro e; rw [←e,sub_self] at lossId
      have z := (mul_eq_zero.mp lossId.symm).resolve_left w.ne'
      exact mono.injOn ap bp (sub_eq_zero.mp (sq_eq_zero_iff.mp z))
    · rintro rfl; rw [sub_self,zero_pow (by decide : 2≠0),mul_zero] at lossId
      exact (sub_eq_zero.mp lossId).symm
  exact ⟨lossId,sub_nonneg.mp nn,eq,⟨fun l z => l.ne (eq.mpr z),
    fun ne => lt_of_le_of_ne (sub_nonneg.mp nn) (fun z => ne (eq.mp z))⟩⟩

end InformationTheory
