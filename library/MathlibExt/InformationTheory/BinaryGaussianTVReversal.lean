/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds
public import MathlibExt.InformationTheory.MeasurePinsker
public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.Probability.Distributions.GaussianCdf

open Set Real MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval ProbabilityTheory
open MathlibExt.Probability.TotalVariationDistance (totalVariationDist)
open MathlibExt.InformationTheory.MeasurePinsker
  (abs_sub_le_totalVariationDist totalVariationDist_eq_of_isHahnDecomposition)

namespace InformationTheory

noncomputable section

-- On any set where every point is nearer to n than to m, the unit-variance
-- Gaussian at n dominates the one at m as a restricted measure.
private lemma restrict_unit_normal_le {s : Set ℝ} (hs : MeasurableSet s)
    (m n : ℝ) (h : ∀ x ∈ s, (x - n) ^ 2 ≤ (x - m) ^ 2) :
    (gaussianReal m 1).restrict s ≤ (gaussianReal n 1).restrict s := by
  rw [gaussianReal_of_var_ne_zero m (one_ne_zero : (1:ℝ≥0) ≠ 0),
    gaussianReal_of_var_ne_zero n (one_ne_zero : (1:ℝ≥0) ≠ 0),
    restrict_withDensity hs, restrict_withDensity hs]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem (μ := volume) hs] with x hx
  change ENNReal.ofReal (gaussianPDFReal m 1 x) ≤
    ENNReal.ofReal (gaussianPDFReal n 1 x)
  apply ENNReal.ofReal_le_ofReal
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (by linarith only [h x hx])

private lemma normal_pdf_bound (x : ℝ) : gaussianPDFReal 0 1 x ≤ 5/12 := by
  have hπ : 0 < 2*π := by positivity
  have hs : (12/5 : ℝ) ≤ sqrt (2*π) := by
    apply (Real.le_sqrt (by norm_num) hπ.le).2
    linarith only [Real.pi_gt_three]
  have hc : (sqrt (2*π))⁻¹ ≤ 5/12 := by
    rw [← one_div, div_le_iff₀ (Real.sqrt_pos.mpr hπ)]
    linarith only [hs]
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  exact (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))).trans hc

private lemma normal_cdf_increment {u v : ℝ} (huv : u ≤ v) :
    cdf (gaussianReal 0 1) v - cdf (gaussianReal 0 1) u ≤ (5/12)*(v-u) := by
  let f : ℝ → ℝ := fun x => (5/12)*x - cdf (gaussianReal 0 1) x
  have hd (x : ℝ) : HasDerivAt f (5/12-gaussianPDFReal 0 1 x) x := by
    have hh := ((hasDerivAt_id x).const_mul (5/12 : ℝ)).sub (hasDerivAt_stdNormal_cdf x)
    change HasDerivAt f (5/12*1-gaussianPDFReal 0 1 x) x at hh
    simpa only [mul_one] using hh
  have hm : Monotone f := by
    refine monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) (fun x => ?_)
    rw [(hd x).deriv]
    exact sub_nonneg.mpr (normal_pdf_bound x)
  have h := hm huv
  dsimp only [f] at h
  linarith only [h]

private lemma gaussian_shift_upper {ε : ℝ} (hε : 0 ≤ ε) :
    totalVariationDist (gaussianReal ε 1) (gaussianReal 0 1) ≤ (5/12)*ε := by
  have hh : IsHahnDecomposition (gaussianReal ε 1) (gaussianReal 0 1) (Iic (ε/2)) := by
    refine ⟨measurableSet_Iic, ?_, ?_⟩
    · apply restrict_unit_normal_le measurableSet_Iic
      intro x hx
      have hx' : x ≤ ε/2 := hx
      nlinarith only [mul_nonneg hε (sub_nonneg.mpr hx')]
    · apply restrict_unit_normal_le measurableSet_Iic.compl
      intro x hx
      have hx' : ε/2 ≤ x := (lt_of_not_ge (show ¬ x ≤ ε/2 from hx)).le
      nlinarith only [mul_nonneg hε (sub_nonneg.mpr hx')]
  have hshift : (gaussianReal ε 1).real (Iic (ε/2)) =
      cdf (gaussianReal 0 1) (-(ε/2)) := by
    rw [← cdf_eq_real, cdf_gaussianReal_eq_std ε (ε/2) (v := 1) one_ne_zero]
    simp only [NNReal.coe_one, Real.sqrt_one, div_one]
    congr 1; ring
  rw [totalVariationDist_eq_of_isHahnDecomposition hh, hshift, ← cdf_eq_real]
  have h := normal_cdf_increment (u := -(ε/2)) (v := ε/2) (by linarith)
  linarith only [h]

private lemma coin_lower (ε : ℝ) (p : unitInterval)
    (hp : (p : ℝ) = exp ε / (1 + exp ε)) :
    tanh (ε/2) ≤ totalVariationDist (bernoulliMeasure true false p)
      (bernoulliMeasure true false (unitInterval.symm p)) := by
  have hm (r : unitInterval) : (bernoulliMeasure true false r).real {true} = (r:ℝ) := by
    simp
  have h := abs_sub_le_totalVariationDist (μ := bernoulliMeasure true false p)
    (ν := bernoulliMeasure true false (unitInterval.symm p))
    (B := ({true} : Set Bool)) (measurableSet_singleton true)
  rw [hm, hm, unitInterval.coe_symm_eq] at h
  have hb : (p:ℝ) - (1-(p:ℝ)) = tanh (ε/2) := by
    rw [hp, Real.tanh_half_eq]
    apply (eq_div_iff (show 1+exp (-ε) ≠ 0 by positivity)).2
    rw [exp_neg]
    field_simp [(exp_pos ε).ne', (show 1+exp ε ≠ 0 by positivity)]; ring
  rw [← hb]
  exact (le_abs_self _).trans h

/-- **Binary and Gaussian total variations separate at short shifts.**
Suppose the displacement is positive and at most one. The Boolean experiment
compares the logistic bias with its complement. Its variation distance
exceeds that of the corresponding unit normal translation by at least
one twenty-fourth of the displacement. Both distances use the supremum over
measurable events.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.38, p. 182, second display, asks for the strict
ordering near zero. A quantitative margin and an explicit interval are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem binary_gaussian_tv_reversal {ε : ℝ} (hε : 0 < ε) (h₁ : ε ≤ 1)
    (p : unitInterval) (hp : (p : ℝ) = exp ε / (1 + exp ε)) :
    totalVariationDist (gaussianReal ε 1) (gaussianReal 0 1) + ε/24 ≤
      totalVariationDist (bernoulliMeasure true false p)
        (bernoulliMeasure true false (unitInterval.symm p)) := by
  have hg := gaussian_shift_upper hε.le
  have hb := coin_lower ε p hp
  have ht := Real.sub_pow_three_div_three_le_tanh (x := ε/2) (by linarith)
  have h₂ : ε^2 ≤ 1 := pow_le_one₀ hε.le h₁
  have h₃ := mul_le_mul_of_nonneg_right h₂ hε.le
  nlinarith only [hg, hb, ht, h₃]

end
end InformationTheory
