/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.WeightedGaussianObservation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory intervalIntegral Set

/-- **Conditioning a Gaussian on a bounded interval strictly reduces its variance.**
Let $p$ be the original Gaussian density with mean $\mu$ and variance $v>0$, let $Z$ be the
probability of $[a,b]$ and $m$ the conditional mean on the interval. For $a<b$, the interval
has positive probability $Z$, and its conditional mean $m$ satisfies $a<m<b$. The shift from
the original mean is $v(p(a)-p(b))/Z$. The reduction in variance equals
$v((m-a)p(a)+(b-m)p(b))/Z$ and is positive.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the standard Gaussian density and its
distribution function. The conditional mean and variance of a positive-variance Gaussian
observed in a bounded nondegenerate interval, including strict variance loss, are proved here
and not stated in that notation. -/
theorem gaussian_interval_variance_contraction (μ a b : ℝ) (v : NNReal) [NeZero v] (hab : a < b) :
    let p := gaussianPDFReal μ v
    let Z := ∫ x in a..b,p x
    let m := (∫ x in a..b,x*p x)/Z
    let V := (∫ x in a..b,(x-m)^2*p x)/Z
    0<Z ∧ m ∈ Ioo a b ∧ m=μ+(v:ℝ)*(p a-p b)/Z ∧
      (v:ℝ)-V=(v:ℝ)*((m-a)*p a+(b-m)*p b)/Z ∧ V<v := by
  intro p Z m V
  have vp : 0<(v:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr (NeZero.ne v))
  have pd x : HasDerivAt p ((μ-x)/v*p x) x := hasDerivAt_gaussianPDFReal_argument ..
  have pc : Continuous p := continuous_iff_continuousAt.mpr (fun x => (pd x).continuousAt)
  have pp x : 0<p x := gaussianPDFReal_pos μ v x (NeZero.ne v)
  have int (h : ℝ → ℝ) (hc : Continuous h) : IntervalIntegrable h volume a b :=
    hc.intervalIntegrable ..
  have zp : 0<Z := intervalIntegral_pos_of_pos (int _ pc) pp hab
  have mz : m*Z=(∫ x in a..b,x*p x) := div_mul_cancel₀ _ zp.ne'
  have center c : (∫ x in a..b,(x-c)*p x)=(m-c)*Z := by
    have e (x : ℝ) : (x-c)*p x=x*p x-c*p x := by ring
    simp_rw [e]; rw [intervalIntegral.integral_sub (int (fun x => x*p x) (by fun_prop))
      (int (fun x => c*p x) (by fun_prop)),intervalIntegral.integral_const_mul,←mz]
    dsimp only [Z]; ring
  have inside : m∈Ioo a b := by
    have h := intervalIntegral_pos_of_pos_on (int (fun x => (x-a)*p x) (by fun_prop))
      (fun x hx => mul_pos (sub_pos.mpr hx.1) (pp x)) hab
    have g := intervalIntegral_pos_of_pos_on (int (fun x => (b-x)*p x) (by fun_prop))
      (fun x hx => mul_pos (sub_pos.mpr hx.2) (pp x)) hab
    rw [center] at h; have neg x : (b-x)*p x= -((x-b)*p x) := by ring
    simp_rw [neg,intervalIntegral.integral_neg,center] at g
    exact ⟨by nlinarith only [h,zp],by nlinarith only [g,zp]⟩
  have first : m=μ+(v:ℝ)*(p a-p b)/Z := by
    have eq := integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (fun x _ => (pd x).const_mul (-(v:ℝ))) (int _ (by fun_prop))
    have cancel x : -(v:ℝ)*((μ-x)/v*p x)=(x-μ)*p x := by field_simp; ring
    simp_rw [cancel,center] at eq; apply (sub_eq_iff_eq_add'.mp ?_ : m=_)
    apply (eq_div_iff zp.ne').mpr; linarith only [eq]
  have second : (v:ℝ)-V=(v:ℝ)*((m-a)*p a+(b-m)*p b)/Z := by
    let F := fun x : ℝ => (v:ℝ)*((x-m)*p x)
    have hd x : HasDerivAt F ((v:ℝ)*p x-(x-m)^2*p x+(μ-m)*((x-m)*p x)) x := by
      have h := (((hasDerivAt_id x).sub_const m).mul (pd x)).const_mul (v:ℝ)
      apply h.congr_deriv; dsimp only [id_eq]; field_simp; ring
    have eq := integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun x _ => hd x)
      (int _ (by fun_prop))
    rw [intervalIntegral.integral_add (int _ (by fun_prop)) (int _ (by fun_prop)),
      intervalIntegral.integral_sub (int _ (by fun_prop)) (int _ (by fun_prop)),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      center,sub_self,zero_mul,mul_zero,add_zero] at eq
    have sz : V*Z=(∫ x in a..b,(x-m)^2*p x) := div_mul_cancel₀ _ zp.ne'
    rw [eq_div_iff zp.ne']; dsimp only [F] at eq; change (v:ℝ)*Z-_=_ at eq; linarith only [eq,sz]
  refine ⟨zp,inside,first,second,?_⟩
  have pnum := add_pos (mul_pos (sub_pos.mpr inside.1) (pp a))
    (mul_pos (sub_pos.mpr inside.2) (pp b))
  linarith only [second,div_pos (mul_pos vp pnum) zp]

end MathlibExt.Probability
