/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Probability.Distributions.Gaussian.Real
import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds
public import MathlibExt.InformationTheory.ChernoffInformation
public import MathlibExt.InformationTheory.RenyiDivergence
public import MathlibExt.InformationTheory.ScalarGaussianKL

open Set Real MeasureTheory ProbabilityTheory
open MathlibExt.InformationTheory (bernoulliMass bernoulliKL chernoffCoeff)
open MathlibExt.InformationTheory.RenyiDivergence (gaussianPDFReal_rpow_mul_rpow)
open MathlibExt.InformationTheory.ScalarGaussianKL (klDiv_gaussianReal_same_variance)

namespace InformationTheory

noncomputable section

private lemma tanh_strict_below {x : ℝ} (hx : 0 < x) : tanh x < x := by
  let f := fun t : ℝ => t - tanh t
  have hd (t : ℝ) : HasDerivAt f ((tanh t)^2) t := by
    convert (hasDerivAt_id' t).sub (hasDerivAt_tanh t) using 1; ring
  have hc : Continuous f :=
    continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hm : StrictMonoOn f (Ici (0:ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn ?_
    intro t ht
    rw [interior_Ici] at ht
    have ht' : 0 < tanh t := by
      rw [tanh_eq_sinh_div_cosh]
      exact div_pos (sinh_pos_iff.mpr ht) (cosh_pos t)
    rw [(hd t).deriv]
    exact pow_pos ht' _
  have h := hm (show (0:ℝ) ∈ Ici 0 from le_rfl) hx.le hx
  simpa [f, sub_pos] using h

private def gap (x : ℝ) : ℝ := x^2/2 - log (cosh x)

private lemma gap_mono : StrictMonoOn gap (Ici (0:ℝ)) := by
  have hd (x : ℝ) : HasDerivAt gap (x-tanh x) x := by
    have h := ((hasDerivAt_pow 2 x).div_const 2).sub
      ((hasDerivAt_cosh x).log (cosh_pos x).ne')
    apply h.congr_deriv
    rw [tanh_eq_sinh_div_cosh]
    norm_num
  have hc : Continuous gap :=
    continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  refine strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn ?_
  intro t ht
  rw [interior_Ici] at ht
  rw [(hd t).deriv]
  exact sub_pos.mpr (tanh_strict_below ht)

private lemma gap_abs (x : ℝ) : gap |x| = gap x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · simp [gap, abs_of_nonpos h, cosh_neg]

private lemma atom_power (u v a Z : ℝ) (hZ : 0 < Z) :
    (exp u / Z)^a * (exp v / Z)^(1-a) =
      exp (a*u + (1-a)*v) / Z := by
  rw [rpow_def_of_pos (div_pos (exp_pos u) hZ),
    rpow_def_of_pos (div_pos (exp_pos v) hZ), ← exp_add,
    log_div (exp_pos u).ne' hZ.ne', log_div (exp_pos v).ne' hZ.ne',
    log_exp, log_exp]
  calc
    _ = exp ((a*u+(1-a)*v) - log Z) := by congr 1; ring
    _ = _ := by rw [exp_sub, exp_log hZ]

private lemma twice_exp_cosh (u v : ℝ) :
    2 * exp u * cosh v = exp (u+v) + exp (u-v) := by
  rw [cosh_eq, exp_add, exp_sub, exp_neg]
  ring

private lemma coin_coeff (ε α : ℝ) :
    let p := exp ε / (1+exp ε)
    chernoffCoeff (bernoulliMass p) (bernoulliMass (1-p)) α =
      cosh ((α-1/2)*ε) / cosh (ε/2) := by
  let Z := 1 + exp ε
  let p := exp ε / Z
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hq : 1-p = exp 0 / Z := by
    rw [exp_zero]
    dsimp only [p]
    field_simp [hZ.ne']; dsimp only [Z]; ring
  have hnum : 2*exp (ε/2)*cosh ((α-1/2)*ε) =
      exp (α*ε) + exp ((1-α)*ε) := by
    rw [twice_exp_cosh,
      show ε/2 + (α-1/2)*ε = α*ε by ring,
      show ε/2 - (α-1/2)*ε = (1-α)*ε by ring]
  have hden : 2*exp (ε/2)*cosh (ε/2) = Z := by
    rw [twice_exp_cosh, sub_self, exp_zero, show ε/2+ε/2 = ε by ring]
    dsimp only [Z]
    ring
  change chernoffCoeff (bernoulliMass p) (bernoulliMass (1-p)) α = _
  calc
    _ = p^α * (1-p)^(1-α) + (1-p)^α * p^(1-α) := by
      simp only [chernoffCoeff, bernoulliMass, Fintype.sum_bool, Bool.false_eq_true,
        ↓reduceIte, sub_sub_cancel]
    _ = (exp (α*ε) + exp ((1-α)*ε))/Z := by
      rw [hq]
      dsimp only [p]
      rw [atom_power ε 0 α Z hZ, atom_power 0 ε α Z hZ]
      simp [add_div]
    _ = _ := by
      rw [← hnum, ← hden]
      field_simp [(cosh_pos (ε/2)).ne', (exp_pos (ε/2)).ne']

private lemma coin_nonunit_lt {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) (hne : α ≠ 1) :
    let p := exp ε / (1+exp ε)
    log (chernoffCoeff (bernoulliMass p) (bernoulliMass (1-p)) α)/(α-1) <
      α*ε^2/2 := by
  dsimp only
  rw [coin_coeff ε α, log_div (cosh_pos _).ne' (cosh_pos _).ne']
  have hy : 0 < ε/2 := by linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hx : |(α-1/2)*ε| < ε/2 := by
      apply abs_lt.mpr
      constructor
      · nlinarith only [mul_pos hα hε]
      · nlinarith only [mul_pos (sub_pos.mpr hlt) hε]
    have h := gap_mono (abs_nonneg ((α-1/2)*ε)) hy.le hx
    rw [gap_abs] at h
    unfold gap at h
    apply (div_lt_iff_of_neg (sub_neg.mpr hlt)).2
    nlinarith only [h]
  · have hx : ε/2 < (α-1/2)*ε := by
      nlinarith only [mul_pos (sub_pos.mpr hgt) hε]
    have h := gap_mono hy.le (hy.trans hx).le hx
    unfold gap at h
    apply (div_lt_iff₀ (sub_pos.mpr hgt)).2
    nlinarith only [h]

private lemma coin_unit_lt {ε : ℝ} (hε : 0 < ε) :
    let p := exp ε / (1+exp ε)
    bernoulliKL p (1-p) < ε^2/2 := by
  let p := exp ε / (1+exp ε)
  have hZ : 0 < 1+exp ε := by positivity
  have hp : 0 < p := div_pos (exp_pos ε) hZ
  have hq : 1-p = 1/(1+exp ε) := by
    dsimp only [p]
    field_simp [hZ.ne']; ring
  have hqpos : 0 < 1-p := hq ▸ one_div_pos.mpr hZ
  have hr : p/(1-p) = exp ε := by
    apply (div_eq_iff hqpos.ne').2
    rw [hq]
    dsimp only [p]
    ring
  have hr' : (1-p)/p = exp (-ε) := by rw [exp_neg, ← hr, inv_div]
  have hb : 2*p-1 = tanh (ε/2) := by
    rw [tanh_half_eq]
    apply (eq_div_iff (by positivity : 1+exp (-ε) ≠ 0)).2
    rw [exp_neg]
    dsimp only [p]
    field_simp [hZ.ne', (exp_pos ε).ne']; ring
  change bernoulliKL p (1-p) < _
  unfold bernoulliKL
  rw [sub_sub_cancel, hr, hr', log_exp, log_exp]
  have h := mul_lt_mul_of_pos_right
    (tanh_strict_below (show 0 < ε/2 by linarith)) hε
  rw [← hb] at h
  nlinarith only [h]

private lemma gaussian_coeff (ε α : ℝ) :
    (∫ x : ℝ, gaussianPDFReal ε 1 x ^ α *
        gaussianPDFReal 0 1 x ^ (1-α)) = exp (α*(α-1)*ε^2/2) := by
  simp_rw [gaussianPDFReal_rpow_mul_rpow ε 0 (v := 1) one_ne_zero α]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ one_ne_zero, mul_one]
  simp

/-- **Strict Rényi ordering of a swapped binary pair and a Gaussian shift.**
With positive shift $\varepsilon$, take the two Bernoulli success
probabilities $p=e^\varepsilon/(1+e^\varepsilon)$ and $1-p$. At every
positive order their directed Rényi divergence is strictly below that of
the unit-variance normals with means $\varepsilon$ and $0$. The latter
divergence is $\alpha\varepsilon^2/2$ in nats. At order one both quantities
are interpreted as KL divergence.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.38, first display, p. 182, asks to prove this strict
comparison. The separate small-shift total-variation comparison is not asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem binary_gaussian_renyi_order {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    let p := exp ε / (1+exp ε)
    let B := if α = 1 then bernoulliKL p (1-p)
      else log (chernoffCoeff (bernoulliMass p) (bernoulliMass (1-p)) α)/(α-1)
    let G := if α = 1 then (klDiv (gaussianReal ε 1) (gaussianReal 0 1)).toReal
      else log (∫ x : ℝ, gaussianPDFReal ε 1 x ^ α *
        gaussianPDFReal 0 1 x ^ (1-α))/(α-1)
    B < G ∧ G = α*ε^2/2 := by
  dsimp only
  by_cases he : α = 1
  · subst α
    simp only [one_mul]
    rw [klDiv_gaussianReal_same_variance ε 0 1 (by norm_num)]
    simp only [sub_zero, NNReal.coe_one, mul_one,
      ENNReal.toReal_ofReal (show 0 ≤ ε^2/2 by positivity)]
    exact ⟨coin_unit_lt hε, rfl⟩
  · simp only [ite_eq_right he, gaussian_coeff, log_exp]
    have hg : α*(α-1)*ε^2/2/(α-1) = α*ε^2/2 := by
      field_simp [sub_ne_zero.mpr he]
    rw [hg]
    exact ⟨coin_nonunit_lt hε hα he, rfl⟩

end
end InformationTheory
