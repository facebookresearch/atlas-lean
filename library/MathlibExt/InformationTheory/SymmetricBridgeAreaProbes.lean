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
open Real Set MeasureTheory

/-- **Independent noise moves the best symmetric Brownian-bridge area probes toward the center.**
For a centered unit Brownian bridge, estimate its integral on $[0,1]$ linearly from readings
at $t,1-t$, where $0\le t\le1/2$. The two readings have independent centered measurement
errors, uncorrelated with the bridge and each of variance $v>0$. The optimal coefficients
are both $t(1-t)/[2(t+v)]$. The unique optimal $t$ is the positive root of
$3t^2+(4v-1)t-2v=0$, strictly between $1/3$ and $1/2$. These results concern the variance
of error in the area, not the integral of pointwise prediction variances.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660, asks about squared risk in a fixed linear design.
Proved here: the area-risk optimum for symmetric noisy observations of a bridge.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem symmetric_bridge_area_probes (v : ℝ) (vp : 0 < v) :
    let B := fun t : ℝ => (∫ s in (0:ℝ)..t,s*(1-t))+(∫ s in t..1,t*(1-s))
    let Q := fun t x y : ℝ => 1/12+(t*(1-t)+v)*(x^2+y^2)+2*t^2*x*y-2*B t*(x+y)
    let W := fun t : ℝ => t*(1-t)/(2*(t+v)); let G := fun t : ℝ => (t*(1-t))^2/(t+v)
    let b := 4*v-1; let q := (-b+sqrt (b^2+24*v))/6
    q∈Ioo (1/3:ℝ) (1/2) ∧ 3*q^2+b*q-2*v=0 ∧
      ∀ t∈Icc (0:ℝ) (1/2),B t=t*(1-t)/2 ∧ ∀ x y,
        Q t x y=(1/12-G t/2)+
      (t+v)/2*(x+y-2*W t)^2+(t*(1-2*t)+v)/2*(x-y)^2 ∧
          Q q (W q) (W q)≤Q t x y ∧ (Q t x y=Q q (W q) (W q) ↔ t=q ∧ x=W q ∧ y=W q) := by
  intro B Q W G b q
  have pos : 0<b^2+24*v := by positivity
  have rs := sq_sqrt pos.le; have root : 3*q^2+b*q-2*v=0 := by dsimp only [q]; nlinarith only [rs]
  have sqp := sqrt_pos.mpr pos
  have qp : 0<q := by dsimp only [q]; nlinarith only [rs,sqp,vp,sq_nonneg b]
  have lower : 1/3<q := by
    by_contra! z; dsimp only [b] at root
    nlinarith only [root,vp,mul_nonneg qp.le (sub_nonneg.mpr z),
      mul_nonneg vp.le (by linarith only [z] : 0≤1/3-q)]
  have upper : q<1/2 := by
    by_contra! z; dsimp only [b] at root
    nlinarith only [root,z,mul_nonneg qp.le (sub_nonneg.mpr z),
      mul_nonneg vp.le (sub_nonneg.mpr z)]
  have area t : B t=t*(1-t)/2 := by
    dsimp only [B]
    rw [intervalIntegral.integral_mul_const,integral_id,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (intervalIntegrable_const)
        ((by fun_prop : Continuous (fun s : ℝ => s)).intervalIntegrable _ _),
      intervalIntegral.integral_const,integral_id]; norm_num; ring
  have gder t (nz : 0<t+v) : HasDerivAt G (t*(1-t)*(q-t)*(3*(q+t)+b)/(t+v)^2) t := by
    have u := (hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)
    convert ((u.pow 2).div ((hasDerivAt_id t).add_const v) nz.ne') using 1 <;>
      first | rfl | simp; dsimp only [b] at root ⊢; field_simp;
                    nlinarith only [congrArg (fun z : ℝ => z*(t-t^2)) root]
  have dpos t (h : t∈Ioo (0:ℝ) q) : 0<deriv G t := by
    rw [(gder _ (add_pos h.1 vp)).deriv]; have a : 0<1-t := by linarith only [h.2,upper]
    have c : 0<3*(q+t)+b := by dsimp only [b]; linarith only [lower,h.1,vp]
    exact div_pos (mul_pos (mul_pos (mul_pos h.1 a) (sub_pos.mpr h.2)) c)
      (sq_pos_of_pos (add_pos h.1 vp))
  have dneg t (h : t∈Ioo q (1/2:ℝ)) : deriv G t<0 := by
    rw [(gder _ (by linarith only [qp,h.1,vp])).deriv]; have tp := qp.trans h.1
    have a : 0<1-t := by linarith only [h.2]
    have c : 0<3*(q+t)+b := by dsimp only [b]; linarith only [lower,tp,vp]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos tp a) (sub_neg.mpr h.1)) c)
      (sq_pos_of_pos (add_pos tp vp))
  have inc : StrictMonoOn G (Icc 0 q) := strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun t h => (gder t (by linarith only [h.1,vp])).continuousAt.continuousWithinAt)
    (by rw [interior_Icc]; exact dpos)
  have dec : StrictAntiOn G (Icc q (1/2)) := strictAntiOn_of_deriv_neg (convex_Icc ..)
    (fun t h => (gder t (by linarith only [qp,h.1,vp])).continuousAt.continuousWithinAt)
    (by rw [interior_Icc]; exact dneg)
  have gap t (ht : 0≤t) x y : Q t x y=(1/12-G t/2)+
      (t+v)/2*(x+y-2*W t)^2+(t*(1-2*t)+v)/2*(x-y)^2 := by
    dsimp only [Q,G,W]; rw [area]; have nz := add_pos_of_nonneg_of_pos ht vp; field_simp; ring
  have best : Q q (W q) (W q)=1/12-G q/2 := by rw [gap _ qp.le]; ring
  refine ⟨⟨lower,upper⟩,root,?_⟩; intro t ht; refine ⟨area _,?_⟩; intro x y
  have glt (ne : t≠q) : G t<G q := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact inc ⟨ht.1,h.le⟩ ⟨qp.le,le_rfl⟩ h
    · exact dec ⟨le_rfl,upper.le⟩ ⟨h.le,ht.2⟩ h
  have g : G t≤G q := by
    by_cases e : t=q
    · rw [e]
    · exact (glt e).le
  have p₁ : 0<(t+v)/2 := by linarith only [ht.1,vp]
  have p₂ : 0<(t*(1-2*t)+v)/2 := by
    nlinarith only [mul_nonneg ht.1 (by linarith only [ht.2] : 0≤1-2*t),vp]
  have z := gap t ht.1 x y; refine ⟨z,?_,?_⟩
  · rw [best,z]
    nlinarith only [g,mul_nonneg p₁.le (sq_nonneg (x+y-2*W t)),
      mul_nonneg p₂.le (sq_nonneg (x-y))]
  · constructor
    · intro e; rw [best] at e
      have zeros := mul_nonneg p₁.le (sq_nonneg (x+y-2*W t))
      have zero₂ := mul_nonneg p₂.le (sq_nonneg (x-y))
      have eq : t=q := by by_contra ne; linarith only [z,e,glt ne,zeros,zero₂]
      have k₁ : (t+v)/2*(x+y-2*W t)^2=0 := by linarith only [e,z,g,zeros,zero₂]
      have k₂ : (t*(1-2*t)+v)/2*(x-y)^2=0 := by linarith only [e,z,g,zeros,zero₂]
      have u := sq_eq_zero_iff.mp ((mul_eq_zero.mp k₁).resolve_left p₁.ne')
      have l := sq_eq_zero_iff.mp ((mul_eq_zero.mp k₂).resolve_left p₂.ne')
      rw [eq] at u; exact ⟨eq,by linarith only [u,l],by linarith only [u,l]⟩
    · rintro ⟨rfl,rfl,rfl⟩; rfl

end InformationTheory
