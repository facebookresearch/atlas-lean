/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Real Set

/-- **The centered Gaussian interval is uniquely shortest at any prescribed interior mass.**
Among intervals of the same positive half-width, the standard normal assigns maximal mass
only to the one centered at zero. If the desired mass is $p\in(0,1)$, the minimal half-width
is the $(1+p)/2$ quantile. An interval of this width reaches the target only at center zero.

Sources: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, introduces the standard Gaussian density and cdf.
The non-strict maximization of interval mass at fixed half-width at center zero is the
one-dimensional case of Anderson's theorem: T. W. Anderson, "The integral of a symmetric
unimodal function over a symmetric convex set and some probability inequalities",
Proc. Amer. Math. Soc. 6 (1955), 170–176 (not read; unverified). The strict uniqueness at fixed
half-width and the dual shortest interval at prescribed mass, including uniqueness, are proved
here. -/
theorem shortest_gaussian_interval (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    let F := cdf (gaussianReal 0 1)
    let M := fun c h : ℝ => F (c+h)-F (c-h)
    let q := cdfQuantile (gaussianReal 0 1) ((1+p)/2)
    (∀ h,0<h → ∀ c,M c h ≤ M 0 h ∧ (M c h=M 0 h ↔ c=0)) ∧
      0<q ∧ M 0 q=p ∧ (∀ c h,p ≤ M c h → q ≤ h) ∧ ∀ c,p ≤ M c q ↔ c=0 := by
  intro F M q
  let φ := gaussianPDFReal 0 1
  have order x y (h : x^2<y^2) : φ y<φ x := by
    dsimp only [φ,gaussianPDFReal_def]; simp only [NNReal.coe_one,mul_one,sub_zero];
    apply mul_lt_mul_of_pos_left _ (by positivity); apply exp_lt_exp.mpr; linarith
  have D c h : HasDerivAt (fun z => M z h) (φ (c+h)-φ (c-h)) c := by
    convert (((hasDerivAt_stdNormal_cdf (c+h)).comp c
      ((hasDerivAt_id c).add_const h)).sub
      ((hasDerivAt_stdNormal_cdf (c-h)).comp c ((hasDerivAt_id c).sub_const h))) using 1 <;>
      simp [M,F,φ,Function.comp_def,Pi.sub_def]
  have best h (pos : 0<h) c : M c h ≤ M 0 h ∧ (M c h=M 0 h ↔ c=0) := by
    have inc : StrictMonoOn (fun c => M c h) (Iic 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Iic _)
        (fun c _ => (D c h).continuousAt.continuousWithinAt)
      rw [interior_Iic]; intro c neg; rw [(D c h).deriv]; apply sub_pos.mpr; apply order
      have : c<0 := neg; nlinarith only [mul_neg_of_neg_of_pos this pos]
    have dec : StrictAntiOn (fun c => M c h) (Ici 0) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _)
        (fun c _ => (D c h).continuousAt.continuousWithinAt)
      rw [interior_Ici]; intro c posc; rw [(D c h).deriv]; apply sub_neg.mpr; apply order
      have : 0<c := posc; nlinarith only [mul_pos this pos]
    rcases lt_trichotomy c 0 with s|s|s
    · have e := inc s.le (le_refl 0) s; exact ⟨e.le,iff_of_false e.ne s.ne⟩
    · simp [s]
    · have e := dec (le_refl 0) s.le s; exact ⟨e.le,iff_of_false e.ne s.ne'⟩
  have posq : 0<q := cdfQuantile_gaussianReal_pos ⟨by linarith [hp.1],by linarith [hp.2]⟩
  have cent h : M 0 h=2*F h-1 := by
    dsimp only [M,F]; rw [zero_add,zero_sub,cdf_gaussianReal_neg]; ring
  have fq : F q=(1+p)/2 := cdf_cdfQuantile_eq_of_continuous _
    (continuous_cdf_gaussianReal 0 one_ne_zero)
    ⟨by linarith [hp.1],by linarith [hp.2]⟩
  have mass : M 0 q=p := by rw [cent,fq]; ring
  have mono : StrictMono F := strictMono_cdf_gaussianReal 0 one_ne_zero
  refine ⟨best,posq,mass,?_,?_⟩
  · intro c h low; have pos : 0<h := by
      by_contra! hz; have e := mono.monotone (by linarith : c+h ≤ c-h)
      dsimp [M] at low; linarith [hp.1]
    have bound := low.trans (best h pos c).1; rw [←mass,cent,cent] at bound
    exact mono.le_iff_le.mp (by linarith)
  · intro c; rw [←mass]
    exact ⟨fun e => (best q posq c).2.mp ((best q posq c).1.antisymm e),fun e => by rw [e]⟩

end MathlibExt.Probability
