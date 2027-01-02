/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance

/-!
# Positive random features for the exponential attention kernel

Attention gives a key $k$ the weight $e^{\langle q, k\rangle}$ for a query $q$, before the weights
are normalized; this exponential kernel, not the softmax itself, is what random features estimate.
For $w$ drawn from the standard Gaussian of a finite-dimensional real inner product space, the
positive features $\varphi_w(x) = e^{\langle w, x\rangle - \|x\|^2/2}$ give the estimate
$\varphi_w(q)\varphi_w(k)$ of $e^{\langle q, k\rangle}$ from one draw. It is unbiased and positive,
with variance $e^{2\langle q, k\rangle}(e^{\|q + k\|^2} - 1)$. The trigonometric estimate
$e^{(\|q\|^2 + \|k\|^2)/2}\cos\langle w, q - k\rangle$ is unbiased too, with variance
$e^{\|q\|^2 + \|k\|^2}(1 - e^{-\|q - k\|^2})^2/2$. For a key opposite to a nonzero query the
positive estimate has variance $0$ and the trigonometric one a positive variance.

* `posFeature`, `trigEstimate`: the positive feature, and the trigonometric estimate from one draw.
* `posFeature_pos`: positive features are positive.
* `integral_posFeature_mul`, `variance_posFeature_mul`: the mean and the variance of the positive
  estimate.
* `integral_trigEstimate`, `variance_trigEstimate`: the mean and the variance of the trigonometric
  estimate.
* `opposite_keys`: for a key opposite to a nonzero query the positive features have variance $0$ and
  the trigonometric ones a positive variance.

**Reading.** For $\|q\| = 2$ and $k = -q$ the positive estimate has variance $0$, and the
trigonometric one $e^8(1 - e^{-16})^2/2$, more than $1000$ (tests).

## References

* K. Choromanski et al., *Rethinking Attention with Performers*, ICLR, 2021.
* A. Rahimi and B. Recht, *Random Features for Large-Scale Kernel Machines*, NeurIPS, 2007.
-/

@[expose] public section

namespace Cslib.MachineLearning.Attention.PositiveRandomFeatures

open Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The positive feature.** For vectors $w$ and $x$ of a real inner product space,
$\varphi_w(x) = e^{\langle w, x\rangle - \|x\|^2/2}$.

Source: K. Choromanski et al., *Rethinking Attention with Performers*, ICLR, 2021, Lemma 1, in
substance. -/
noncomputable def posFeature (w x : E) : ℝ := exp (⟪w, x⟫ - ‖x‖ ^ 2 / 2)

/-- **The trigonometric estimate from one draw.** For vectors $q$, $k$ and $w$ of a real inner
product space, $e^{(\|q\|^2 + \|k\|^2)/2}\cos\langle w, q - k\rangle$.

Source: introduced here, as notation, for the trigonometric features of A. Rahimi and B. Recht,
*Random Features for Large-Scale Kernel Machines*, NeurIPS, 2007, applied to
$e^{\langle q, k\rangle}$ as in K. Choromanski et al., *Rethinking Attention with Performers*, ICLR,
2021, in substance. -/
noncomputable def trigEstimate (q k w : E) : ℝ := exp ((‖q‖ ^ 2 + ‖k‖ ^ 2) / 2) * cos ⟪w, q - k⟫


-- the law of `⟪w, a⟫` for a standard Gaussian `w`
private theorem map_inner (a : E) :
    (stdGaussian E).map (fun w => ⟪w, a⟫) = gaussianReal 0 (‖a‖ ^ 2).toNNReal := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ a)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at h
  have e : (fun w => ⟪w, a⟫) = ⇑(innerSL ℝ a) := by
    ext w; rw [innerSL_apply_apply, real_inner_comm]
  rw [e, h]

omit [FiniteDimensional ℝ E] in
-- measurability of `w ↦ ⟪w, a⟫`
private theorem measurable_inner_const (a : E) : Measurable fun w : E => ⟪w, a⟫ :=
  (continuous_id.inner continuous_const).measurable

-- an integral of a function of `⟪w, a⟫` is an integral against a real Gaussian
private theorem integral_comp_inner (a : E) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ w, g ⟪w, a⟫ ∂(stdGaussian E) = ∫ x, g x ∂(gaussianReal 0 (‖a‖ ^ 2).toNNReal) := by
  rw [← map_inner, integral_map (measurable_inner_const a).aemeasurable hg.aestronglyMeasurable]

-- integrability of a function of `⟪w, a⟫`
private theorem integrable_comp_inner (a : E) {g : ℝ → ℝ}
    (hi : Integrable g (gaussianReal 0 (‖a‖ ^ 2).toNNReal)) :
    Integrable (fun w => g ⟪w, a⟫) (stdGaussian E) := by
  rw [← map_inner] at hi
  exact hi.comp_measurable (measurable_inner_const a)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
-- the variance parameter of the law of `⟪w, a⟫`
private theorem coe_toNNReal_sq (a : E) : ((‖a‖ ^ 2).toNNReal : ℝ) = ‖a‖ ^ 2 :=
  Real.coe_toNNReal _ (sq_nonneg _)

-- the moment generating function of `⟪w, a⟫` at one
private theorem integral_exp_inner (a : E) :
    ∫ w, exp ⟪w, a⟫ ∂(stdGaussian E) = exp (‖a‖ ^ 2 / 2) := by
  rw [integral_comp_inner a continuous_exp]
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := (‖a‖ ^ 2).toNNReal)) 1
  simp only [mgf, id, one_mul, zero_add, one_pow, mul_one, coe_toNNReal_sq] at h
  exact h

-- `exp ⟪w, a⟫` is integrable
private theorem integrable_exp_inner (a : E) :
    Integrable (fun w => exp ⟪w, a⟫) (stdGaussian E) :=
  integrable_comp_inner a (by simpa using integrable_exp_mul_gaussianReal (μ := 0) 1)

-- the mean of `cos ⟪w, a⟫`
private theorem integral_cos_inner (a : E) :
    ∫ w, cos ⟪w, a⟫ ∂(stdGaussian E) = exp (-(‖a‖ ^ 2 / 2)) := by
  rw [integral_comp_inner a continuous_cos]
  set γ := gaussianReal 0 (‖a‖ ^ 2).toNNReal
  have h := charFun_gaussianReal (μ := 0) (v := (‖a‖ ^ 2).toNNReal) 1
  rw [charFun_apply_real] at h
  have hint : Integrable (fun x : ℝ => Complex.exp (((1 : ℝ) : ℂ) * x * Complex.I)) γ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => by
      simp [Complex.norm_exp_ofReal_mul_I])
  calc ∫ x, cos x ∂γ = ∫ x, RCLike.re (Complex.exp (((1 : ℝ) : ℂ) * x * Complex.I)) ∂γ := by
        congr 1; ext x
        simp [Complex.exp_ofReal_mul_I_re]
    _ = RCLike.re (∫ x, Complex.exp (((1 : ℝ) : ℂ) * x * Complex.I) ∂γ) := integral_re hint
    _ = exp (-(‖a‖ ^ 2 / 2)) := by
        rw [h, coe_toNNReal_sq]
        simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul, one_pow,
          mul_one, zero_sub, RCLike.re_to_complex]
        rw [show -(((‖a‖ ^ 2 : ℝ) : ℂ) / 2) = ((-(‖a‖ ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_ofReal_re]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
-- the product of two positive features
private theorem posFeature_mul (w q k : E) :
    posFeature w q * posFeature w k = exp (-((‖q‖ ^ 2 + ‖k‖ ^ 2) / 2)) * exp ⟪w, q + k⟫ := by
  simp only [posFeature, ← exp_add, inner_add_right]
  congr 1; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
-- the square of the product of two positive features
private theorem posFeature_mul_sq (w q k : E) :
    (posFeature w q * posFeature w k) ^ 2 =
      exp (-(‖q‖ ^ 2 + ‖k‖ ^ 2)) * exp ⟪w, (2 : ℝ) • (q + k)⟫ := by
  rw [posFeature_mul, mul_pow, ← exp_nat_mul, ← exp_nat_mul, inner_smul_right]
  congr 2
  push_cast; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Positive features are positive.** For vectors $w$ and $x$ of a real inner product space,
$\varphi_w(x) > 0$.

Source: derived here. -/
theorem posFeature_pos (w x : E) : 0 < posFeature w x := exp_pos _

/-- **The positive estimate from one draw is unbiased, for $w$ drawn from the standard Gaussian of a
finite-dimensional real inner product space.** For vectors $q$ and $k$ of a finite-dimensional real
inner product space and $w$ drawn from its standard Gaussian, the mean of $\varphi_w(q)\varphi_w(k)$
is $e^{\langle q, k\rangle}$.

Source: K. Choromanski et al., *Rethinking Attention with Performers*, ICLR, 2021, Lemma 1, in
substance. -/
theorem integral_posFeature_mul (q k : E) :
    ∫ w, posFeature w q * posFeature w k ∂(stdGaussian E) = exp ⟪q, k⟫ := by
  simp_rw [posFeature_mul]
  rw [integral_const_mul, integral_exp_inner, ← exp_add, norm_add_sq_real]
  congr 1; ring

/-- **The variance of the positive estimate from one draw is
$e^{2\langle q, k\rangle}(e^{\|q + k\|^2} - 1)$, for $w$ drawn from the standard Gaussian of a
finite-dimensional real inner product space.** For vectors $q$ and $k$ of a finite-dimensional real
inner product space and $w$ drawn from its standard Gaussian, the variance of
$\varphi_w(q)\varphi_w(k)$ is $e^{2\langle q, k\rangle}(e^{\|q + k\|^2} - 1)$.

Source: K. Choromanski et al., *Rethinking Attention with Performers*, ICLR, 2021, Lemma 2, in
substance. -/
theorem variance_posFeature_mul (q k : E) :
    Var[fun w => posFeature w q * posFeature w k; stdGaussian E] =
      exp (2 * ⟪q, k⟫) * (exp (‖q + k‖ ^ 2) - 1) := by
  have hm : Measurable fun w => posFeature w q * posFeature w k := by
    unfold posFeature; fun_prop
  have hsq : Integrable (fun w => (posFeature w q * posFeature w k) ^ 2) (stdGaussian E) := by
    simp_rw [posFeature_mul_sq]
    exact (integrable_exp_inner _).const_mul _
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hsq)]
  change ∫ w, (posFeature w q * posFeature w k) ^ 2 ∂(stdGaussian E) -
    (∫ w, posFeature w q * posFeature w k ∂(stdGaussian E)) ^ 2 = _
  simp_rw [posFeature_mul_sq]
  rw [integral_const_mul, integral_exp_inner, integral_posFeature_mul, ← exp_add, ← exp_nat_mul,
    norm_smul, mul_pow, Real.norm_two, norm_add_sq_real, mul_sub, mul_one, ← exp_add]
  congr 2
  ring

/-- **The trigonometric estimate from one draw is unbiased, for $w$ drawn from the standard Gaussian
of a finite-dimensional real inner product space.** For vectors $q$ and $k$ of a finite-dimensional
real inner product space and $w$ drawn from its standard Gaussian, the mean of
$e^{(\|q\|^2 + \|k\|^2)/2}\cos\langle w, q - k\rangle$ is $e^{\langle q, k\rangle}$.

Source: K. Choromanski et al., *Rethinking Attention with Performers*, ICLR, 2021, section 2.3, in
substance. -/
theorem integral_trigEstimate (q k : E) :
    ∫ w, trigEstimate q k w ∂(stdGaussian E) = exp ⟪q, k⟫ := by
  unfold trigEstimate
  rw [integral_const_mul, integral_cos_inner, ← exp_add, norm_sub_sq_real]
  congr 1; ring

/-- **The variance of the trigonometric estimate from one draw is
$e^{\|q\|^2 + \|k\|^2}(1 - e^{-\|q - k\|^2})^2/2$, for $w$ drawn from the standard Gaussian of a
finite-dimensional real inner product space.** For vectors $q$ and $k$ of a finite-dimensional real
inner product space and $w$ drawn from its standard Gaussian, the variance of
$e^{(\|q\|^2 + \|k\|^2)/2}\cos\langle w, q - k\rangle$ is
$e^{\|q\|^2 + \|k\|^2}(1 - e^{-\|q - k\|^2})^2/2$.

Source: K. Choromanski et al., *Rethinking Attention with Performers*, ICLR, 2021, Lemma 2, in
substance. -/
theorem variance_trigEstimate (q k : E) :
    Var[trigEstimate q k; stdGaussian E] =
      exp (‖q‖ ^ 2 + ‖k‖ ^ 2) * (1 - exp (-‖q - k‖ ^ 2)) ^ 2 / 2 := by
  have hm : Measurable (trigEstimate q k) := by unfold trigEstimate; fun_prop
  have hb : MemLp (trigEstimate q k) 2 (stdGaussian E) := by
    refine MemLp.of_bound hm.aestronglyMeasurable (exp ((‖q‖ ^ 2 + ‖k‖ ^ 2) / 2))
      (Filter.Eventually.of_forall fun w => ?_)
    rw [trigEstimate, norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_right (exp_pos _).le (Real.abs_cos_le_one _)
  rw [variance_eq_sub hb]
  change ∫ w, trigEstimate q k w ^ 2 ∂(stdGaussian E) -
    (∫ w, trigEstimate q k w ∂(stdGaussian E)) ^ 2 = _
  have hsq : ∀ w, trigEstimate q k w ^ 2 =
      exp (‖q‖ ^ 2 + ‖k‖ ^ 2) * (1 / 2 + cos ⟪w, (2 : ℝ) • (q - k)⟫ / 2) := fun w => by
    rw [trigEstimate, mul_pow, ← exp_nat_mul, cos_sq, inner_smul_right]
    congr 2; push_cast; ring
  simp_rw [hsq]
  have hc : Integrable (fun w => cos ⟪w, (2 : ℝ) • (q - k)⟫) (stdGaussian E) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun w => by
      simpa using Real.abs_cos_le_one _)
  rw [integral_const_mul, integral_add (integrable_const _) (hc.div_const _), integral_const,
    integral_div, integral_cos_inner, integral_trigEstimate, norm_smul, mul_pow, Real.norm_two]
  simp only [probReal_univ]
  have e1 : exp ⟪q, k⟫ ^ 2 = exp (‖q‖ ^ 2 + ‖k‖ ^ 2) * exp (-‖q - k‖ ^ 2) := by
    rw [← exp_nat_mul, ← exp_add, norm_sub_sq_real]; congr 1; push_cast; ring
  have e2 : exp (-((2 : ℝ) ^ 2 * ‖q - k‖ ^ 2 / 2)) = exp (-‖q - k‖ ^ 2) ^ 2 := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [e1, e2]
  ring

/-- **For a key opposite to a nonzero query the positive features have variance $0$ and the
trigonometric ones a positive variance, for $w$ drawn from the standard Gaussian of a
finite-dimensional real inner product space.** For a nonzero vector $q$ of a finite-dimensional real
inner product space, the key $k = -q$ and $w$ drawn from its standard Gaussian, the positive
estimate $\varphi_w(q)\varphi_w(-q)$ has variance $0$, and the trigonometric estimate has a positive
variance.

Source: K. Choromanski et al., *Rethinking Attention with Performers*, ICLR, 2021, section 2.3, in
substance, for the comparison at small kernel values. -/
theorem opposite_keys {q : E} (hq : q ≠ 0) :
    Var[fun w => posFeature w q * posFeature w (-q); stdGaussian E] = 0 ∧
      0 < Var[trigEstimate q (-q); stdGaussian E] := by
  refine ⟨by simp [variance_posFeature_mul], ?_⟩
  rw [variance_trigEstimate]
  have hpos : 0 < ‖q - -q‖ := norm_pos_iff.2 (by
    rw [sub_neg_eq_add, ← two_smul ℝ q]; exact smul_ne_zero two_ne_zero hq)
  have hlt : exp (-‖q - -q‖ ^ 2) < 1 := exp_lt_one_iff.2 (by nlinarith)
  have : 0 < (1 - exp (-‖q - -q‖ ^ 2)) ^ 2 := by nlinarith
  positivity

end Cslib.MachineLearning.Attention.PositiveRandomFeatures
