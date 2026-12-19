/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal

private noncomputable abbrev γ := gaussianReal 0 1
private noncomputable abbrev φ := gaussianPDFReal 0 1

private lemma mills {h : ℝ} (hp : 0 < h) : γ.real (Ioi h)≤φ h/h := by
  rw [measureReal_def,gaussianReal_apply_eq_integral 0 (by norm_num : (1:ℝ≥0)≠0),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
      fun y _ => gaussianPDFReal_nonneg ..)]
  let C := (sqrt (2*π))⁻¹*exp (h^2/2)
  have he := integral_exp_mul_Ioi (neg_lt_zero.mpr hp) h
  have le : (∫ y in Ioi h,φ y)≤ ∫ y in Ioi h,C*exp (-h*y) := by
    apply setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp) h).const_mul C) measurableSet_Ioi
    intro y _; dsimp only [C,φ,gaussianPDFReal]; simp only [NNReal.coe_one,mul_one,sub_zero]
    rw [mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity); apply exp_le_exp.mpr
    nlinarith only [sq_nonneg (y-h)]
  apply le.trans_eq; rw [integral_const_mul,he]; dsimp only [C,φ,gaussianPDFReal]
  simp only [NNReal.coe_one,mul_one,sub_zero]; rw [← mul_div_assoc]; field_simp; ring_nf
  rw [← exp_add]; ring_nf

/-- **Gaussian smoothing of a density improves the Markov tail by a logarithmic factor.**
Let $f\ge0$ have integral one under the standard normal law. Smooth it by averaging at
mean $rx$ and variance $1-r^2$ for $0<r<1$. Write $c=\sqrt{1-r^2}$. For $ct>1$, the
standard Gaussian mass on which the smoothed value exceeds $t$ is at most
$1/(\sqrt\pi\,ct\sqrt{\ln(ct)})$. In particular, $t$ times this probability tends to zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.31(a–f,h), pp. 378–379, which asks for an improved Markov
tail for a Gaussian-smoothed nonnegative density. The explicit finite-threshold bound via a
pointwise kernel estimate is proved here; the tightness construction in part (g) is not claimed. -/
theorem gaussian_smoothing_tail (r : Set.Ioo (0 : ℝ) 1) (f : ℝ → ℝ) (nn : ∀ y, 0 ≤ f y)
    (H : (∫ y, f y ∂gaussianReal 0 1) = 1) :
    let V := 1 - (r : ℝ) ^ 2
    let c := sqrt V
    let U := fun x : ℝ => ∫ y, f y ∂gaussianReal (r*x) V.toNNReal
    (∀ t : ℝ, 1 < c*t → (gaussianReal 0 1).real {x | t < U x} ≤ 1/(sqrt π*c*t*sqrt (log (c*t)))) ∧
      Tendsto (fun t : ℝ => t * (gaussianReal 0 1).real {x | t < U x}) atTop (𝓝 0) := by
  intro V c U
  have vp : 0<V := by
    dsimp [V]; nlinarith only [mul_pos (sub_pos.mpr r.property.2)
      (by linarith [r.property.1] : 0<1+(r:ℝ))]
  have cp : 0<c := sqrt_pos.mpr vp
  have val : (V.toNNReal:ℝ)=V := by simp [vp.le]
  have vn : V.toNNReal≠0 := by intro e; rw [e,NNReal.coe_zero] at val; linarith
  have mass : (∫ y,φ y*f y)=1 := by
    simpa only [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0),smul_eq_mul]
      using H
  have int : Integrable (fun y => φ y*f y) := by
    by_contra ne; rw [integral_undef ne] at mass; norm_num at mass
  have point x : U x≤exp (x^2/2)/c := by
    have compare y : gaussianPDFReal (r*x) V.toNNReal y ≤ (exp (x^2/2)/c)*φ y := by
      simp only [φ,gaussianPDFReal,val,NNReal.coe_one,mul_one,sub_zero,
        sqrt_mul (by positivity : 0≤2*π)]
      have e : -(y-(r:ℝ)*x)^2/(2*V) ≤ x^2/2-y^2/2 := by
        apply (div_le_iff₀ (by positivity)).mpr; dsimp only [V]
        nlinarith only [sq_nonneg (x-(r:ℝ)*y)]
      have h := mul_le_mul_of_nonneg_left (exp_le_exp.mpr e) (by positivity : 0≤(sqrt (2*π)*c)⁻¹)
      rw [exp_sub] at h
      apply h.trans_eq
      rw [show -(y^2)/2= -(y^2/2) by ring,exp_neg]; ring
    dsimp only [U]; rw [integral_gaussianReal_eq_integral_smul vn]; simp only [smul_eq_mul]
    have le := integral_mono_of_nonneg
      (ae_of_all _ fun y => mul_nonneg (gaussianPDFReal_nonneg ..) (nn y))
      (int.const_mul (exp (x^2/2)/c)) (ae_of_all _ fun y =>
        (mul_le_mul_of_nonneg_right (compare y) (nn y)).trans_eq (mul_assoc ..))
    simpa only [integral_const_mul,mass,mul_one] using le
  have atT (t : ℝ) (ht : 1<c*t) : γ.real {x | t<U x} ≤ 1/(sqrt π*c*t*sqrt (log (c*t))) := by
    let h := sqrt (2*log (c*t))
    have lpos := log_pos ht; have hp : 0<h := sqrt_pos.mpr (by positivity)
    have hs : h^2=2*log (c*t) := sq_sqrt (by positivity)
    have sub : {x | t<U x} ⊆ Iio (-h) ∪ Ioi h := by
      intro x hx; by_contra no; have e := (lt_div_iff₀ cp).mp (lt_of_lt_of_le hx (point x))
      have sq : x^2≤h^2 := by apply sq_le_sq.mpr; rw [abs_of_pos hp,abs_le]; simpa [not_or] using no
      have l := (log_lt_iff_lt_exp (by linarith : 0<c*t)).mpr
        (by linarith only [e] : c*t<exp (x^2/2)); linarith
    have neg : γ.real (Iio (-h))=γ.real (Ioi h) := by
      have eq : γ.map (fun x => -x)=γ := by simp [γ,gaussianReal_map_neg]
      conv_rhs => rw [← eq,map_measureReal_apply measurable_neg measurableSet_Ioi]
      congr 1; ext x; simp
    apply (measureReal_mono sub).trans; apply (measureReal_union_le ..).trans; rw [neg]
    have two := add_le_add (mills hp) (mills hp); apply two.trans_eq
    dsimp only [φ,gaussianPDFReal]; simp only [NNReal.coe_one,mul_one,sub_zero,hs]
    rw [show -(2*log (c*t))/2= -log (c*t) by ring,exp_neg,exp_log (by linarith)]
    have tp : 0<t := by by_contra! bad; linarith [mul_nonpos_of_nonneg_of_nonpos cp.le bad]
    dsimp only [h]; rw [sqrt_mul (by norm_num : (0:ℝ)≤2),sqrt_mul (by norm_num : (0:ℝ)≤2)]
    field_simp [tp.ne',cp.ne',(sqrt_pos.mpr lpos).ne']; ring_nf
    norm_num [sq_sqrt]
  refine ⟨atT,?_⟩
  have top : Tendsto (fun t : ℝ => c*t) atTop atTop := tendsto_id.const_mul_atTop cp
  have lim := (tendsto_const_nhds (x := 1/(sqrt π*c))).div_atTop
    (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp top))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using mul_nonneg ht.le measureReal_nonneg
  · filter_upwards [top.eventually (eventually_gt_atTop 1),eventually_gt_atTop (0:ℝ)] with t ht tp
    have h := mul_le_mul_of_nonneg_left (atT t ht) tp.le
    convert h using 1; dsimp only [Function.comp_apply]; field_simp [tp.ne']

end MathlibExt.Complexity
