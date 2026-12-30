/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **The best interior time for a three-probe decay fit is strictly before the midpoint.**
At time $t$ record a baseline plus a positive amplitude times $e^{-rt}$, with rate $r>0$.
Three independent equally precise probes use times $0,x,T$, $0\le x\le T$ and $T>0$.
To estimate baseline, amplitude and rate jointly, the absolute local response Jacobian is
uniquely maximized at $x=1/r-T/(e^{rT}-1)$. This lies strictly between zero and $T/2$;
the displacement from the midpoint is not a prescribed fraction of the observation span.
The Jacobian is zero at the endpoints and positive in absolute value at the optimum.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660, asks about the accuracy of estimation in a specified
linear design. Proved here: the interior time for joint fitting in an offset exponential model.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem free_baseline_decay_probe_placement (r T a : ℝ) (rp : 0 < r) (tp : 0 < T)
    (ap : 0 < a) :
    let E := fun t : ℝ => exp (-r*t); let slope := fun t : ℝ => -a*t*E t
    let J := fun x => (E x-1)*slope T-(E T-1)*slope x
    let m := 1/r-T/(exp (r*T)-1)
    m∈Ioo (0:ℝ) (T/2) ∧ 0 < |J m| ∧ ∀ x∈Icc (0:ℝ) T, |J x| ≤ |J m| ∧ (|J x| = |J m| ↔ x=m) := by
  intro E slope J m
  let A := 1-E T; let b := T/(exp (r*T)-1); let F := fun x : ℝ => (x+b)*E x
  have rt := mul_pos rp tp; have ez := exp_pos (r*T)
  have den := sub_pos.mpr (one_lt_exp_iff.mpr rt)
  have e : E T=1/exp (r*T) := by dsimp only [E]; rw [neg_mul,exp_neg,one_div]
  have posA : 0<A := by
    dsimp only [A]; rw [e]; exact sub_pos.mpr ((div_lt_one ez).mpr (one_lt_exp_iff.mpr rt))
  have bb : A*b=T*E T := by dsimp only [A,b]; rw [e]; field_simp
  have lower : 0<m := by
    dsimp only [m]; apply sub_pos.mpr; rw [div_lt_div_iff₀ den rp]
    linarith only [add_one_lt_exp rt.ne']
  have upperBound z (zp : 0<z) : 2*(exp z-1)<z*(exp z+1) := by
    let G := fun t : ℝ => t*(exp t+1)-2*(exp t-1)
    let H := fun t : ℝ => 1+(t-1)*exp t
    have dg t : HasDerivAt G (H t) t := by
      convert (((hasDerivAt_id t).mul ((hasDerivAt_exp t).add_const 1)).sub
        (((hasDerivAt_exp t).sub_const 1).const_mul 2)) using 1 <;> first | rfl | simp [H]; ring
    have dh t : HasDerivAt H (t*exp t) t := by
      convert ((((hasDerivAt_id t).sub_const 1).mul (hasDerivAt_exp t)).const_add 1) using 1 <;>
        first | rfl | simp; ring
    have ih : StrictMonoOn H (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun x _ => (dh x).continuousAt.continuousWithinAt) (by
        rw [interior_Ici]; intro x hx; rw [(dh x).deriv]; exact mul_pos hx (exp_pos _))
    have ig : StrictMonoOn G (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun x _ => (dg x).continuousAt.continuousWithinAt) (by
      rw [interior_Ici]; intro x hx; rw [(dg x).deriv]
      have s := ih (show (0:ℝ)∈Ici 0 from le_rfl) (show x∈Ici 0 from hx.le) hx
      simpa [H] using s)
    have s := ig (show (0:ℝ)∈Ici 0 from le_rfl) (show z∈Ici 0 from zp.le) zp
    dsimp only [G] at s; rw [exp_zero] at s; linarith only [s]
  have upper : m<T/2 := by dsimp only [m]; field_simp; linarith only [upperBound _ rt]
  have mt : m<T := by linarith only [upper,tp]
  have g t : J t= -a*A*(F t-b) := by
    dsimp only [J,slope,F]; have e := bb; dsimp only [A] at e ⊢
    nlinarith only [e,congrArg (fun z : ℝ => a*z*E t) e,congrArg (fun z : ℝ => a*z) e]
  have der t : HasDerivAt F (E t*r*(m-t)) t := by
    have e : HasDerivAt E (E t*(-r)) t := by
      convert (((hasDerivAt_id t).const_mul (-r)).exp) using 1 <;> simp [E]
    convert (((hasDerivAt_id t).add_const b).mul e) using 1
    · rfl
    · simp only [one_mul,id_eq,mul_neg]; change E t*r*(1/r-b-t)=_; field_simp; ring
  have inc : StrictMonoOn F (Iic m) := strictMonoOn_of_deriv_pos (convex_Iic _)
    (fun t _ => (der t).continuousAt.continuousWithinAt) (by
      rw [interior_Iic]; intro t ht; rw [(der t).deriv]
      exact mul_pos (mul_pos (exp_pos _) rp) (sub_pos.mpr ht))
  have dec : StrictAntiOn F (Ici m) := strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun t _ => (der t).continuousAt.continuousWithinAt) (by
      rw [interior_Ici]; intro t ht; rw [(der t).deriv]
      exact mul_neg_of_pos_of_neg (mul_pos (exp_pos _) rp) (sub_neg.mpr ht))
  have zero : F 0=b := by simp [F,E]
  have end₁ : F T=b := by dsimp only [F]; dsimp only [A] at bb; linarith only [bb]
  have fm : b<F m := zero ▸ inc lower.le le_rfl lower
  have non t (ht : t∈Icc (0:ℝ) T) : b≤F t := by
    rcases le_total t m with l|l
    · exact zero ▸ inc.monotoneOn lower.le l ht.1
    · exact end₁ ▸ dec.antitoneOn l mt.le ht.2
  have val t (h : b≤F t) : |J t|=a*A*(F t-b) := by
    rw [g,neg_mul,neg_mul,abs_neg,abs_of_nonneg (mul_nonneg (mul_pos ap posA).le (sub_nonneg.mpr
      h))]
  refine ⟨⟨lower,upper⟩,val _ fm.le ▸ mul_pos (mul_pos ap posA) (sub_pos.mpr fm),?_⟩
  intro t ht; rw [val _ (non _ ht),val _ fm.le]; by_cases eq : t=m
  · rw [eq]; simp
  have h : F t<F m := by
    rcases lt_or_gt_of_ne eq with l|l
    · exact inc l.le le_rfl l
    · exact dec le_rfl l.le l
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith only [h]) (mul_pos ap posA).le
  · exact iff_of_false (by intro z; have j := mul_left_cancel₀ (mul_pos ap posA).ne' z; linarith
    only [j,h]) eq

end InformationTheory
