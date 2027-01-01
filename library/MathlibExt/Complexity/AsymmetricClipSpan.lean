/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set MeasureTheory

/-- **Coverage and squared-error clipping can allocate a fixed span differently for exponential
tails.**
A two-sided exponential density with mode zero decays at rates $a,b>0$ on the left and
right. Split a span $w>0$ as $[-x,w-x]$, bracketing the mode. The coverage-optimal left
width is $bw/(a+b)$. The squared-error-optimal width adds $2\log(b/a)/(a+b)$ before
clipping to $[0,w]$. Both optima are unique. Integrals below omit the positive common
density height at the mode, which does not affect the optimizers.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 11.57, p. 352, measures how far a real value lies outside an
interval. The comparison of fixed-span allocations minimizing squared clipping loss or discarded
probability is proved here. -/
theorem asymmetric_clip_span (a b w : ℝ) (pa : 0 < a) (pb : 0 < b) (pw : 0 < w) :
    let tail := fun (k : ℕ) (r l : ℝ) => ∫ t in Ioi (0:ℝ),t^k*exp (-(r*(t+l)))
    let cost := fun k x => tail k a x+tail k b (w-x)
    let z := b*w/(a+b); let h := z+2*log (b/a)/(a+b); let v := max 0 (min w h)
    z∈Ioo (0:ℝ) w ∧ v∈Icc (0:ℝ) w ∧ ∀ x∈Icc (0:ℝ) w,
      (cost 0 z≤cost 0 x ∧ (cost 0 z=cost 0 x ↔ x=z)) ∧
      (cost 2 v≤cost 2 x ∧ (cost 2 v=cost 2 x ↔ x=v)) := by
  intro tail cost z h v
  have ab := add_pos pa pb
  have integral (k : ℕ) r l (pr : 0<r) : tail k r l=exp (-(r*l))*((1/r)^(k+1)*(k.factorial:ℝ)) := by
    have f t : (t:ℝ)^k*exp (-(r*(t+l)))=exp (-(r*l))*(t^k*exp (-(r*t))) := by
      rw [show -(r*(t+l))= -(r*l)+ -(r*t) by ring,exp_add]; ring
    dsimp only [tail]; simp_rw [f,integral_const_mul]
    have e := integral_rpow_mul_exp_neg_mul_Ioi (show 0<(k:ℝ)+1 by positivity) pr
    simp_rw [add_sub_cancel_right,Real.rpow_natCast] at e
    rw [Gamma_nat_eq_factorial,←Nat.cast_succ,rpow_natCast] at e; rw [e]
  let F := fun (A B x : ℝ) => A*exp (-a*x)+B*exp (b*(x-w))
  have minAt A B t (pA : 0<A) (pB : 0<B) (bal : a*A*exp (-a*t)=b*B*exp (b*(t-w))) :
      let v := max 0 (min w t); ∀ x∈Icc (0:ℝ) w,F A B v≤F A B x ∧ (F A B v=F A B x ↔ x=v) := by
    intro v; let d := fun x => b*B*exp (b*(x-w))-a*A*exp (-a*x)
    have deriv x : HasDerivAt (F A B) (d x) x := by
      have l := (((hasDerivAt_id x).const_mul (-a)).exp).const_mul A
      have r := ((((hasDerivAt_id x).sub_const w).const_mul b).exp).const_mul B
      convert l.add r using 1
      · funext x; rfl
      · dsimp [d]; ring
    have inc : StrictMono d := by
      intro i j l; dsimp only [d]
      have u := mul_lt_mul_of_pos_left
        (exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right l w) pb)) (mul_pos pb pB)
      have v := mul_lt_mul_of_pos_left
        (exp_lt_exp.mpr (mul_lt_mul_of_neg_left l (neg_lt_zero.mpr pa))) (mul_pos pa pA)
      linarith only [u,v]
    have zero : d t=0 := sub_eq_zero.mpr bal.symm
    have cont : Continuous (F A B) :=
      continuous_iff_continuousAt.mpr fun x => (deriv x).continuousAt
    have down : StrictAntiOn (F A B) (Iic t) := by
      apply strictAntiOn_of_deriv_neg (convex_Iic _) cont.continuousOn
      intro x hx; rw [interior_Iic] at hx; rw [(deriv x).deriv]; exact (inc hx).trans_eq zero
    have up : StrictMonoOn (F A B) (Ici t) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _) cont.continuousOn
      intro x hx; rw [interior_Ici] at hx; rw [(deriv x).deriv]; exact zero ▸ inc hx
    intro x hx; by_cases eq : x=v; · rw [eq]; exact ⟨le_rfl,iff_of_true rfl rfl⟩
    have l : F A B v<F A B x := by
      rcases lt_or_gt_of_ne eq with l|l
      · have vt : v≤t := by
          rcases le_total 0 t with good|neg
          · exact max_le good (min_le_right _ _)
          · dsimp only [v] at l; rw [min_eq_right (neg.trans pw.le),max_eq_left neg] at l
            exact False.elim (not_lt_of_ge hx.1 l)
        exact down (l.le.trans vt) vt l
      · have tv : t≤v := by
          rcases le_total t w with small|large
          · dsimp only [v]; rw [min_eq_right small]; exact le_max_right _ _
          · dsimp only [v] at l; rw [min_eq_left large,max_eq_right pw.le] at l
            exact False.elim (not_lt_of_ge hx.2 l)
        exact up tv (tv.trans l.le) l
    exact ⟨l.le,iff_of_false l.ne eq⟩
  have z0 : 0<z := div_pos (mul_pos pb pw) ab
  have zw : z<w := (div_lt_iff₀ ab).mpr (by nlinarith only [mul_pos pa pw])
  have balance : -a*z=b*(z-w) := by dsimp only [z]; field_simp [ab.ne']; ring
  have balance' : b*(h-w)= -a*h+2*log (b/a) := by dsimp only [h,z]; field_simp [ab.ne']; ring
  have pos := div_pos pb pa
  have zero x : cost 0 x=F (1/a) (1/b) x := by
    dsimp only [cost,F]; rw [integral 0 a _ pa,integral 0 b _ pb]; norm_num
    rw [show -(b*(w-x))=b*(x-w) by ring]; ring
  have two x : cost 2 x=2*F (1/a^3) (1/b^3) x := by
    dsimp only [cost,F]; rw [integral 2 a _ pa,integral 2 b _ pb]; norm_num
    rw [show -(b*(w-x))=b*(x-w) by ring]; ring
  refine ⟨⟨z0,zw⟩,⟨le_max_left _ _,max_le pw.le (min_le_left _ _)⟩,fun x hx => ?_⟩
  have u := minAt (1/a) (1/b) z (by positivity) (by positivity) (by rw [balance]; field_simp) x hx
  rw [min_eq_right zw.le,max_eq_right z0.le] at u
  have v' := minAt (1/a^3) (1/b^3) h (by positivity) (by positivity) (by
    rw [balance',exp_add,show 2*log (b/a)=log (b/a)+log (b/a) by ring,exp_add,exp_log pos]
    field_simp) x hx
  rw [zero,zero,two,two]; refine ⟨u,⟨by linarith only [v'.1],?_⟩⟩
  rw [mul_right_inj' (by norm_num : (2:ℝ)≠0)]; exact v'.2

end MathlibExt.Probability
