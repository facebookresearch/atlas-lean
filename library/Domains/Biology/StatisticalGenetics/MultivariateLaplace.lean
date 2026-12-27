/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Function.JacobianOneDim
import MathlibExt.Probability.Distributions.Gamma
import MathlibExt.Probability.Distributions.GammaMoments
import MathlibExt.Probability.Distributions.GaussianDensity

/-!
# Multivariate Laplace prior

`multivariateLaplacePDFReal` defines the multivariate Laplace density and
`multivariateLaplacePrior` defines its gamma mixture of centred Gaussian measures.

## Main results

* `multivariateLaplace_normalScaleMixture` relates the mixture to its density, mean and
  covariance under a positive dimension and positive definite scale matrix, and states
  its one-dimensional density and variance. The density identity is proved by writing the
  mixture integral with Tonelli's theorem and evaluating the one-dimensional gamma
  integral in closed form.

## References

D. Gianola and R. L. Fernando, "A multiple-trait Bayesian Lasso for genome-enabled analysis
and prediction of complex traits", Genetics 214 (2020), section "Multivariate Laplace prior
distribution for marker effects", Equations (7)–(13),
https://doi.org/10.1534/genetics.119.302934 (PMC7017027).
-/

open MeasureTheory ProbabilityTheory Matrix WithLp

@[expose] public section

noncomputable def multivariateLaplacePDFReal (T : ℕ) (S : Matrix (Fin T) (Fin T) ℝ)
    (β : EuclideanSpace ℝ (Fin T)) : ℝ :=
  (((T : ℝ) * Real.Gamma ((T : ℝ) / 2)) /
    (Real.sqrt S.det * Real.pi ^ ((T : ℝ) / 2) * Real.Gamma (1 + (T : ℝ)) * (2 : ℝ) ^ (1 + T))) *
    Real.exp (-(Real.sqrt (ofLp β ⬝ᵥ S⁻¹ *ᵥ ofLp β)) / 2)

noncomputable def multivariateLaplacePrior (T : ℕ) (S : Matrix (Fin T) (Fin T) ℝ) :
    Measure (EuclideanSpace ℝ (Fin T)) :=
  (ProbabilityTheory.gammaMeasure (((T : ℝ) + 1) / 2) (1 / 8)).bind
    (fun v => ProbabilityTheory.multivariateGaussian 0 (v • S))

private noncomputable def mixingKernel (T : ℕ) (S : Matrix (Fin T) (Fin T) ℝ) :
    Kernel ℝ (EuclideanSpace ℝ (Fin T)) where
  toFun v := multivariateGaussian 0 (v • S)
  measurable' := measurable_multivariateGaussian.comp
    (measurable_const.prodMk (measurable_id.smul measurable_const))

private lemma mixingKernel_apply (T : ℕ) (S : Matrix (Fin T) (Fin T) ℝ) (v : ℝ) :
    mixingKernel T S v = multivariateGaussian 0 (v • S) := rfl

private instance mixingKernel_markov (T : ℕ) (S : Matrix (Fin T) (Fin T) ℝ) :
    IsMarkovKernel (mixingKernel T S) := by
  refine ⟨fun v => ?_⟩
  change IsProbabilityMeasure (multivariateGaussian (ι := Fin T) 0 (v • S))
  infer_instance

private lemma gaussian_eval_mean (T : ℕ) (S : Matrix (Fin T) (Fin T) ℝ)
    (v : ℝ) (i : Fin T) :
    (∫ β, β i ∂multivariateGaussian 0 (v • S)) = 0 := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (IsGaussian.integrable_id (μ := multivariateGaussian 0 (v • S)))
  simpa using h

private lemma gaussian_eval_memLp (T : ℕ) (S : Matrix (Fin T) (Fin T) ℝ)
    (v : ℝ) (i : Fin T) :
    MemLp (fun β => β i) 2 (multivariateGaussian 0 (v • S)) := by
  exact (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 (v • S))).continuousLinearMap_comp
    (EuclideanSpace.proj (𝕜 := ℝ) i)

private lemma gaussian_eval_sq (T : ℕ) (S : Matrix (Fin T) (Fin T) ℝ)
    (hS : S.PosDef) (v : ℝ) (hv : 0 ≤ v) (i : Fin T) :
    (∫ β, (β i) ^ 2 ∂multivariateGaussian 0 (v • S)) = v * S i i := by
  have h := variance_eval_multivariateGaussian (hS.posSemidef.smul hv) i (μ := 0)
  rw [variance_eq_sub (gaussian_eval_memLp T S v i), gaussian_eval_mean] at h
  simpa using h

private lemma prior_eval_memLp (T : ℕ)
    (S : Matrix (Fin T) (Fin T) ℝ) (hS : S.PosDef) (i : Fin T) :
    MemLp (fun β => β i) 2 (multivariateLaplacePrior T S) := by
  have ha : 0 < ((T : ℝ) + 1) / 2 := by positivity
  let := isProbabilityMeasure_gammaMeasure ha (by norm_num : (0 : ℝ) < 1 / 8)
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  change Integrable (fun β => (β i) ^ 2)
    ((mixingKernel T S) ∘ₘ gammaMeasure (((T : ℝ) + 1) / 2) (1 / 8))
  apply (Measure.integrable_comp_iff (by fun_prop)).2
  refine ⟨Filter.Eventually.of_forall (fun v => (gaussian_eval_memLp T S v i).integrable_sq), ?_⟩
  have h := (integrable_id_gammaMeasure ha (by norm_num : (0 : ℝ) < 1 / 8)).mul_const (S i i)
  apply h.congr
  filter_upwards [ae_nonneg_gammaMeasure (((T : ℝ) + 1) / 2) (1 / 8)] with v hv
  simpa only [id_eq, Real.norm_eq_abs, abs_sq, mixingKernel_apply] using
    (gaussian_eval_sq T S hS v hv i).symm

private lemma prior_integral (T : ℕ) (S : Matrix (Fin T) (Fin T) ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin T) → E) (hf : Integrable f (multivariateLaplacePrior T S)) :
    (∫ β, f β ∂multivariateLaplacePrior T S) =
      ∫ v, ∫ β, f β ∂multivariateGaussian 0 (v • S)
        ∂gammaMeasure (((T : ℝ) + 1) / 2) (1 / 8) := by
  change (∫ β, f β ∂((mixingKernel T S) ∘ₘ gammaMeasure (((T : ℝ) + 1) / 2) (1 / 8))) = _
  change Integrable f ((mixingKernel T S) ∘ₘ
    gammaMeasure (((T : ℝ) + 1) / 2) (1 / 8)) at hf
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  simpa only [Kernel.const_apply, mixingKernel_apply] using
    (Kernel.integral_comp (κ := Kernel.const Unit
      (gammaMeasure (((T : ℝ) + 1) / 2) (1 / 8))) (η := mixingKernel T S) (a := ()) hf)

private lemma prior_eval_mean (T : ℕ)
    (S : Matrix (Fin T) (Fin T) ℝ) (hS : S.PosDef) (i : Fin T) :
    (∫ β, β i ∂multivariateLaplacePrior T S) = 0 := by
  have ha : 0 < ((T : ℝ) + 1) / 2 := by positivity
  let := isProbabilityMeasure_gammaMeasure ha (by norm_num : (0 : ℝ) < 1 / 8)
  let : IsProbabilityMeasure (multivariateLaplacePrior T S) :=
    inferInstanceAs (IsProbabilityMeasure ((mixingKernel T S) ∘ₘ
      gammaMeasure (((T : ℝ) + 1) / 2) (1 / 8)))
  rw [prior_integral T S _ ((prior_eval_memLp T S hS i).integrable (by norm_num))]
  simp only [gaussian_eval_mean, integral_zero]

private lemma gaussian_eval_mul (T : ℕ) (S : Matrix (Fin T) (Fin T) ℝ)
    (hS : S.PosDef) (v : ℝ) (hv : 0 ≤ v) (i j : Fin T) :
    (∫ β, β i * β j ∂multivariateGaussian 0 (v • S)) = v * S i j := by
  have h := covariance_eval_multivariateGaussian (hS.posSemidef.smul hv) i j (μ := 0)
  rw [covariance_eq_sub (gaussian_eval_memLp T S v i) (gaussian_eval_memLp T S v j),
    gaussian_eval_mean, gaussian_eval_mean] at h
  simpa using h

private lemma prior_covariance (T : ℕ)
    (S : Matrix (Fin T) (Fin T) ℝ) (hS : S.PosDef) (i j : Fin T) :
    covariance (fun β => β i) (fun β => β j) (multivariateLaplacePrior T S) =
      4 * ((T : ℝ) + 1) * S i j := by
  have ha : 0 < ((T : ℝ) + 1) / 2 := by positivity
  let := isProbabilityMeasure_gammaMeasure ha (by norm_num : (0 : ℝ) < 1 / 8)
  let : IsProbabilityMeasure (multivariateLaplacePrior T S) :=
    inferInstanceAs (IsProbabilityMeasure ((mixingKernel T S) ∘ₘ
      gammaMeasure (((T : ℝ) + 1) / 2) (1 / 8)))
  have hi := prior_eval_memLp T S hS i
  have hj := prior_eval_memLp T S hS j
  rw [covariance_eq_sub hi hj, prior_eval_mean T S hS i,
    prior_eval_mean T S hS j, zero_mul, sub_zero]
  change (∫ β, β i * β j ∂multivariateLaplacePrior T S) = _
  have hint : Integrable (fun β => β i * β j) (multivariateLaplacePrior T S) :=
    hi.integrable_mul hj
  rw [prior_integral T S (fun β => β i * β j) hint]
  calc
    (∫ v, ∫ β, β i * β j ∂multivariateGaussian 0 (v • S)
        ∂gammaMeasure (((T : ℝ) + 1) / 2) (1 / 8)) =
        ∫ v, v * S i j ∂gammaMeasure (((T : ℝ) + 1) / 2) (1 / 8) := by
      apply integral_congr_ae
      filter_upwards [ae_nonneg_gammaMeasure (((T : ℝ) + 1) / 2) (1 / 8)] with v hv
      exact gaussian_eval_mul T S hS v hv i j
    _ = 4 * ((T : ℝ) + 1) * S i j := by
      rw [integral_mul_const, integral_id_gammaMeasure ha (by norm_num)]
      ring

private lemma prior_mean (T : ℕ)
    (S : Matrix (Fin T) (Fin T) ℝ) (hS : S.PosDef) :
    (∫ β, β ∂multivariateLaplacePrior T S) = 0 := by
  have ha : 0 < ((T : ℝ) + 1) / 2 := by positivity
  let := isProbabilityMeasure_gammaMeasure ha (by norm_num : (0 : ℝ) < 1 / 8)
  let : IsProbabilityMeasure (multivariateLaplacePrior T S) :=
    inferInstanceAs (IsProbabilityMeasure ((mixingKernel T S) ∘ₘ
      gammaMeasure (((T : ℝ) + 1) / 2) (1 / 8)))
  ext i
  rw [eval_integral_piLp (fun j => (prior_eval_memLp T S hS j).integrable (by norm_num)),
    prior_eval_mean T S hS i]
  rfl

private lemma scalar_density (S : Matrix (Fin 1) (Fin 1) ℝ) (hS : S.PosDef)
    (β : EuclideanSpace ℝ (Fin 1)) :
    multivariateLaplacePDFReal 1 S β =
      (1 / (2 * Real.sqrt (4 * S 0 0))) *
        Real.exp (-|β 0| / Real.sqrt (4 * S 0 0)) := by
  have hs : 0 < S 0 0 := hS.diag_pos
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hd : 0 < Real.sqrt (S 0 0) := Real.sqrt_pos.2 hs
  have h4 : Real.sqrt (4 * S 0 0) = 2 * Real.sqrt (S 0 0) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show Real.sqrt (4 : ℝ) = 2 by
      convert Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2) using 1; norm_num]
  have hq : ofLp β ⬝ᵥ S⁻¹ *ᵥ ofLp β = (β 0) ^ 2 / S 0 0 := by
    simp [Matrix.inv_subsingleton, Ring.inverse_eq_inv, dotProduct, Matrix.mulVec,
      pow_two, div_eq_mul_inv]
    ring
  have hroot : Real.sqrt ((β 0) ^ 2 / S 0 0) = |β 0| / Real.sqrt (S 0 0) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
  unfold multivariateLaplacePDFReal
  rw [hq, hroot, h4]
  norm_num [Matrix.det_unique, Real.Gamma_add_one, Real.Gamma_one_half_eq,
    ← Real.sqrt_eq_rpow]
  field_simp
  ring

private lemma quadForm_nonneg {T : ℕ} {S : Matrix (Fin T) (Fin T) ℝ}
    (hS : S.PosDef) (β : EuclideanSpace ℝ (Fin T)) :
    0 ≤ ofLp β ⬝ᵥ S⁻¹ *ᵥ ofLp β := by
  rw [← MetaMathlibExt.norm_sq_sqrt_inv_apply hS β]
  positivity

private lemma ae_pos_gammaMeasure {a r : ℝ} :
    ∀ᵐ v ∂gammaMeasure a r, 0 < v := by
  have h0 : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ 0 := by
    rw [ae_iff]
    simp
  have hnn := ae_nonneg_gammaMeasure a r
  have hne : ∀ᵐ v ∂gammaMeasure a r, v ≠ 0 := by
    rw [gammaMeasure, ae_withDensity_iff (measurable_gammaPDF a r)]
    exact h0.mono fun v hv _ => hv
  exact (hne.and hnn).mono fun v ⟨hne', hnn'⟩ =>
    lt_of_le_of_ne hnn' fun h => hne' h.symm

private noncomputable def mixDensityReal (T : ℕ) (S : Matrix (Fin T) (Fin T) ℝ)
    (v : ℝ) (β : EuclideanSpace ℝ (Fin T)) : ℝ :=
  ((Real.sqrt (2 * Real.pi)) ^ T)⁻¹ * (Real.sqrt (v ^ T * S.det))⁻¹ *
    Real.exp (-(v⁻¹ * (ofLp β ⬝ᵥ S⁻¹ *ᵥ ofLp β)) / 2)

private lemma mixDensityReal_eq_gauss (T : ℕ)
    (S : Matrix (Fin T) (Fin T) ℝ) (hS : S.PosDef) {v : ℝ} (hv : 0 < v)
    (β : EuclideanSpace ℝ (Fin T)) :
    mixDensityReal T S v β
      = MetaMathlibExt.multivariateGaussianPDFReal 0 (v • S) β := by
  have hdet : (v • S).det = v ^ T * S.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  have hSunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hinv : (v • S)⁻¹ = v⁻¹ • S⁻¹ := by
    have := invertibleOfNonzero hv.ne'
    have h := Matrix.inv_smul S v hSunit
    rwa [invOf_eq_inv] at h
  have hquad : ofLp β ⬝ᵥ (v • S)⁻¹ *ᵥ ofLp β
      = v⁻¹ * (ofLp β ⬝ᵥ S⁻¹ *ᵥ ofLp β) := by
    rw [hinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  unfold mixDensityReal MetaMathlibExt.multivariateGaussianPDFReal
  simp only [sub_zero]
  rw [Fintype.card_fin, hdet, hquad]

private lemma image_sq_Ioi : (fun u : ℝ => u ^ 2) '' Set.Ioi 0 = Set.Ioi 0 := by
  ext y
  simp only [Set.mem_image, Set.mem_Ioi]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact pow_pos hu 2
  · intro hy
    exact ⟨Real.sqrt y, Real.sqrt_pos.2 hy, Real.sq_sqrt hy.le⟩

private lemma key_sub_sq {r b : ℝ} :
    ∫⁻ v in Set.Ioi (0:ℝ), ENNReal.ofReal ((v ^ ((-1/2 : ℝ))) * Real.exp (-(r*v) - b/v))
      = ENNReal.ofReal 2 * ∫⁻ u in Set.Ioi (0:ℝ),
        ENNReal.ofReal (Real.exp (-(r*u^2) - b/u^2)) := by
  have hf' : ∀ u ∈ Set.Ioi (0:ℝ),
      HasDerivWithinAt (fun u : ℝ => u ^ 2) (2 * u) (Set.Ioi 0) u := by
    intro u _
    have h := (hasDerivAt_pow 2 u).hasDerivWithinAt (s := Set.Ioi (0:ℝ))
    simpa using h
  have hf : Set.InjOn (fun u : ℝ => u ^ 2) (Set.Ioi 0) := by
    intro u hu v hv huv
    simp only [Set.mem_Ioi] at hu hv
    dsimp only at huv
    have h := congrArg Real.sqrt huv
    rwa [Real.sqrt_sq hu.le, Real.sqrt_sq hv.le] at h
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.Ioi (0:ℝ))
    (f := fun u : ℝ => u ^ 2) (f' := fun u : ℝ => 2 * u)
    (g := fun v : ℝ => ENNReal.ofReal ((v ^ ((-1/2 : ℝ))) * Real.exp (-(r*v) - b/v)))
    measurableSet_Ioi hf' hf
  rw [image_sq_Ioi] at hsub
  have hmeas : Measurable (fun u : ℝ =>
      ENNReal.ofReal (Real.exp (-(r*u^2) - b/u^2))) := by
    fun_prop
  rw [hsub, ← lintegral_const_mul _ hmeas]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  simp only [Set.mem_Ioi] at hu
  have hu0 : u ≠ 0 := ne_of_gt hu
  have hpow : ((u ^ 2 : ℝ)) ^ ((-1/2 : ℝ)) = u⁻¹ := by
    have h1 : ((u ^ 2 : ℝ)) = u ^ ((2 : ℝ)) := (Real.rpow_natCast u 2).symm
    rw [h1, ← Real.rpow_mul hu.le, show (2:ℝ)*(-1/2) = -1 by norm_num,
      Real.rpow_neg_one]
  rw [abs_of_pos (show (0:ℝ) < 2*u by positivity),
    ← ENNReal.ofReal_mul (show (0:ℝ) ≤ 2*u by positivity),
    ← ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num), hpow]
  congr 1
  field_simp

private lemma key_half_gauss {r : ℝ} (hr : 0 < r) :
    ∫⁻ u in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-(r*u^2)))
      = ENNReal.ofReal (Real.sqrt (Real.pi/r) / 2) := by
  have heq : (fun u : ℝ => ENNReal.ofReal (Real.exp (-(r*u^2))))
      = fun u : ℝ => ENNReal.ofReal (Real.exp (-r*u^2)) := by
    funext u
    rw [neg_mul]
  rw [heq]
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-r*u^2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq hr).integrableOn
  have h := ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun u => (Real.exp_pos _).le)
  rw [integral_gaussian_Ioi] at h
  exact h.symm

private lemma key_lintegral_zero {r : ℝ} (hr : 0 < r) :
    ∫⁻ v in Set.Ioi (0:ℝ), ENNReal.ofReal ((v ^ ((-1/2 : ℝ))) * Real.exp (-(r*v) - 0/v))
      = ENNReal.ofReal (Real.sqrt (Real.pi/r) * Real.exp (-2*Real.sqrt (r*0))) := by
  have h0 : (fun u : ℝ => ENNReal.ofReal (Real.exp (-(r*u^2) - 0/u^2)))
      = fun u : ℝ => ENNReal.ofReal (Real.exp (-(r*u^2))) := by
    funext u
    simp only [zero_div, sub_zero]
  have hexp : Real.exp (-2*Real.sqrt (r*0)) = 1 := by simp
  rw [key_sub_sq, h0, key_half_gauss hr, hexp, mul_one,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

private lemma image_shift_Ioi {c : ℝ} (hc : 0 < c) :
    (fun u : ℝ => u - c/u) '' Set.Ioi 0 = Set.univ := by
  ext w
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_univ, iff_true]
  have hs_nonneg : (0:ℝ) ≤ w^2 + 4*c := by positivity
  have hs2 : (Real.sqrt (w^2+4*c))^2 = w^2+4*c := Real.sq_sqrt hs_nonneg
  have hsqrt_gt : |w| < Real.sqrt (w^2 + 4*c) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg w) (by linarith)
  have hpos : (0:ℝ) < (w + Real.sqrt (w^2+4*c))/2 := by
    have h4 : -Real.sqrt (w^2+4*c) < w := by
      have h5 : -|w| ≤ w := neg_abs_le w
      linarith [hsqrt_gt]
    linarith
  refine ⟨(w + Real.sqrt (w^2+4*c))/2, hpos, ?_⟩
  have hsum0 : w + Real.sqrt (w^2+4*c) ≠ 0 :=
    ne_of_gt (show (0:ℝ) < w + Real.sqrt (w^2+4*c) by linarith)
  have hu0 : (w + Real.sqrt (w^2+4*c))/2 ≠ 0 := ne_of_gt hpos
  have key : ((w + Real.sqrt (w^2+4*c))/2)^2 - w*((w + Real.sqrt (w^2+4*c))/2) - c = 0 := by
    have h4 : ((w + Real.sqrt (w^2+4*c))/2)^2 - w*((w + Real.sqrt (w^2+4*c))/2) - c
        = ((Real.sqrt (w^2+4*c))^2 - (w^2+4*c))/4 := by ring
    rw [h4, hs2]
    simp
  have e : (w + Real.sqrt (w^2+4*c))/2 - c/((w + Real.sqrt (w^2+4*c))/2) - w
      = (((w + Real.sqrt (w^2+4*c))/2)^2 - w*((w + Real.sqrt (w^2+4*c))/2) - c)
        / ((w + Real.sqrt (w^2+4*c))/2) := by
    field_simp
    ring
  have hsub : (w + Real.sqrt (w^2+4*c))/2 - c/((w + Real.sqrt (w^2+4*c))/2) - w = 0 := by
    rw [e, key, zero_div]
  exact sub_eq_zero.mp hsub

private lemma key_lintegral_pos {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    ∫⁻ v in Set.Ioi (0:ℝ), ENNReal.ofReal ((v ^ ((-1/2 : ℝ))) * Real.exp (-(r*v) - b/v))
      = ENNReal.ofReal (Real.sqrt (Real.pi/r) * Real.exp (-2*Real.sqrt (r*b))) := by
  set c : ℝ := Real.sqrt (b/r) with hc_def
  have hbr : 0 < b/r := div_pos hb hr
  have hc : 0 < c := by rw [hc_def]; exact Real.sqrt_pos.2 hbr
  have hc2 : c^2 = b/r := by rw [hc_def]; exact Real.sq_sqrt hbr.le
  have hsq : (r*c)^2 = r*b := by
    rw [mul_pow, hc2]
    have hr0 : r ≠ 0 := ne_of_gt hr
    field_simp
  have hrc : r*c = Real.sqrt (r*b) := by
    have h1 : 0 ≤ r*c := by positivity
    rw [← hsq, Real.sqrt_sq h1]
  have hexp : ∀ u : ℝ, 0 < u →
      Real.exp (-(r*u^2) - b/u^2)
        = Real.exp (-2*Real.sqrt (r*b)) * Real.exp (-r*(u-c/u)^2) := by
    intro u hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    have e1 : (u-c/u)^2 = u^2 - 2*c + c^2/u^2 := by
      field_simp
      ring
    rw [← Real.exp_add]
    congr 1
    rw [e1, hc2]
    have e5 : r*((b/r)/u^2) = b/u^2 := by
      have hr0 : r ≠ 0 := ne_of_gt hr
      have hu20 : u^2 ≠ 0 := pow_ne_zero 2 hu0
      field_simp
    have key : -r*(u^2-2*c+(b/r)/u^2) = -r*u^2 + 2*r*c - b/u^2 := by
      linear_combination -e5
    rw [key]
    have e2 : 2*r*c = 2*Real.sqrt (r*b) := by rw [mul_assoc, hrc]
    rw [e2]
    ring
  have hmeasK : Measurable (fun u : ℝ =>
      ENNReal.ofReal (Real.exp (-r*(u-c/u)^2))) := by
    fun_prop
  have hK : ∫⁻ u in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-(r*u^2) - b/u^2))
      = ENNReal.ofReal (Real.exp (-2*Real.sqrt (r*b)))
        * ∫⁻ u in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-r*(u-c/u)^2)) := by
    have hcongr : (fun u : ℝ => ENNReal.ofReal (Real.exp (-(r*u^2) - b/u^2)))
        =ᵐ[volume.restrict (Set.Ioi 0)]
        (fun u : ℝ => ENNReal.ofReal (Real.exp (-2*Real.sqrt (r*b)))
          * ENNReal.ofReal (Real.exp (-r*(u-c/u)^2))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      simp only [Set.mem_Ioi] at hu
      rw [hexp u hu, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_congr_ae hcongr, lintegral_const_mul _ hmeasK]
  have hGuniv : ∫⁻ w : ℝ, ENNReal.ofReal (Real.exp (-r*w^2))
      = ENNReal.ofReal (Real.sqrt (Real.pi/r)) := by
    have hint : Integrable (fun w : ℝ => Real.exp (-r*w^2)) volume :=
      integrable_exp_neg_mul_sq hr
    have h := ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun w => (Real.exp_pos _).le)
    rw [integral_gaussian] at h
    exact h.symm
  have hwpos : ∀ u : ℝ, 0 < u → (0:ℝ) < 1 + c/u^2 := by
    intro u hu
    have h1 : (0:ℝ) < c/u^2 := div_pos hc (pow_pos hu 2)
    linarith
  have hf'_w : ∀ u ∈ Set.Ioi (0:ℝ),
      HasDerivWithinAt (fun u : ℝ => u - c/u) (1 + c/u^2) (Set.Ioi 0) u := by
    intro u hu
    simp only [Set.mem_Ioi] at hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    have h2 : HasDerivAt (fun u : ℝ => c/u) (-c/u^2) u := by
      have hdiv := (hasDerivAt_const u c).fun_div (hasDerivAt_id' u) hu0
      simpa using hdiv
    have hsub := (hasDerivAt_id u).sub h2
    have h3 : HasDerivAt (fun u : ℝ => u - c/u) (1 + c/u^2) u := by
      convert hsub using 1
      · rfl
      · ring
    exact h3.hasDerivWithinAt (s := Set.Ioi (0:ℝ))
  have hf_w : Set.InjOn (fun u : ℝ => u - c/u) (Set.Ioi 0) := by
    intro u hu v hv huv
    simp only [Set.mem_Ioi] at hu hv
    dsimp only at huv
    have hu0 : u ≠ 0 := ne_of_gt hu
    have hv0 : v ≠ 0 := ne_of_gt hv
    have huv0 : u * v ≠ 0 := mul_ne_zero hu0 hv0
    have h2 : (u - v) * (u * v + c) = 0 := by
      have h3 : (u - c/u) - (v - c/v) = 0 := sub_eq_zero.mpr huv
      have e : (u - c/u) - (v - c/v) = ((u - v) * (u * v + c)) / (u * v) := by
        field_simp
        ring
      rw [e, div_eq_zero_iff] at h3
      rcases h3 with h3 | h3
      · exact h3
      · exact absurd h3 huv0
    rcases mul_eq_zero.mp h2 with h4 | h4
    · exact sub_eq_zero.mp h4
    · have hpos : (0:ℝ) < u*v + c := by positivity
      exact absurd h4 (ne_of_gt hpos)
  have hwsub := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.Ioi (0:ℝ))
    (f := fun u : ℝ => u - c/u) (f' := fun u : ℝ => 1 + c/u^2)
    (g := fun w : ℝ => ENNReal.ofReal (Real.exp (-r*w^2)))
    measurableSet_Ioi hf'_w hf_w
  rw [image_shift_Ioi hc, setLIntegral_univ, hGuniv] at hwsub
  have hsplit : ∫⁻ u in Set.Ioi (0:ℝ),
        ENNReal.ofReal (|1 + c/u^2|) * ENNReal.ofReal (Real.exp (-r*(u-c/u)^2))
      = (∫⁻ u in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-r*(u-c/u)^2)))
        + ∫⁻ u in Set.Ioi (0:ℝ),
          ENNReal.ofReal ((c/u^2) * Real.exp (-r*(u-c/u)^2)) := by
    have hcongr : (fun u : ℝ => ENNReal.ofReal (|1 + c/u^2|)
          * ENNReal.ofReal (Real.exp (-r*(u-c/u)^2)))
        =ᵐ[volume.restrict (Set.Ioi 0)]
        (fun u : ℝ => ENNReal.ofReal (Real.exp (-r*(u-c/u)^2))
          + ENNReal.ofReal ((c/u^2) * Real.exp (-r*(u-c/u)^2))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      simp only [Set.mem_Ioi] at hu
      have hcu : (0:ℝ) ≤ c/u^2 := le_of_lt (div_pos hc (pow_pos hu 2))
      rw [abs_of_pos (hwpos u hu),
        ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 1 + c/u^2)]
      rw [show (1 + c/u^2) * Real.exp (-r*(u-c/u)^2)
          = Real.exp (-r*(u-c/u)^2) + (c/u^2) * Real.exp (-r*(u-c/u)^2) by ring,
        ENNReal.ofReal_add (Real.exp_pos _).le
          (mul_nonneg hcu (Real.exp_pos _).le)]
    rw [lintegral_congr_ae hcongr, lintegral_add_left hmeasK _]
  have himg_inv : (fun u : ℝ => c/u) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact div_pos hc hu
    · intro hy
      have hy0 : y ≠ 0 := ne_of_gt hy
      have hc0 : c ≠ 0 := ne_of_gt hc
      refine ⟨c/y, div_pos hc hy, ?_⟩
      field_simp
  have hf'_inv : ∀ u ∈ Set.Ioi (0:ℝ),
      HasDerivWithinAt (fun u : ℝ => c/u) (-c/u^2) (Set.Ioi 0) u := by
    intro u hu
    simp only [Set.mem_Ioi] at hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    have hdiv := (hasDerivAt_const u c).fun_div (hasDerivAt_id' u) hu0
    have h2 : HasDerivAt (fun u : ℝ => c/u) (-c/u^2) u := by
      simpa using hdiv
    exact h2.hasDerivWithinAt (s := Set.Ioi (0:ℝ))
  have hf_inv : Set.InjOn (fun u : ℝ => c/u) (Set.Ioi 0) := by
    intro u hu v hv huv
    simp only [Set.mem_Ioi] at hu hv
    dsimp only at huv
    have hu0 : u ≠ 0 := ne_of_gt hu
    have hv0 : v ≠ 0 := ne_of_gt hv
    have hc0 : c ≠ 0 := ne_of_gt hc
    field_simp at huv
    exact huv.symm
  have hphi := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.Ioi (0:ℝ))
    (f := fun u : ℝ => c/u) (f' := fun u : ℝ => -c/u^2)
    (g := fun w : ℝ => ENNReal.ofReal (Real.exp (-r*(w-c/w)^2)))
    measurableSet_Ioi hf'_inv hf_inv
  rw [himg_inv] at hphi
  have hphi2 : ∫⁻ u in Set.Ioi (0:ℝ),
        ENNReal.ofReal (Real.exp (-r*(u-c/u)^2))
      = ∫⁻ u in Set.Ioi (0:ℝ),
        ENNReal.ofReal ((c/u^2) * Real.exp (-r*(u-c/u)^2)) := by
    rw [hphi]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp only [Set.mem_Ioi] at hu
    have hu0 : u ≠ 0 := ne_of_gt hu
    have hc0 : c ≠ 0 := ne_of_gt hc
    have hcc : c/(c/u) = u := by
      field_simp
    have habs : |(-c/u^2 : ℝ)| = c/u^2 := by
      have h : (0:ℝ) ≤ c/u^2 := by positivity
      rw [neg_div, abs_of_nonpos (neg_nonpos.mpr h)]
      ring
    have hsq : (c/u-c/(c/u))^2 = (u-c/u)^2 := by
      rw [hcc]
      ring
    rw [habs, ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ c/u^2), hsq]
  rw [hsplit, ← hphi2] at hwsub
  have hKfin : (∫⁻ u in Set.Ioi (0:ℝ),
      ENNReal.ofReal (Real.exp (-r*(u-c/u)^2))) ≠ ⊤ := by
    have hle : (∫⁻ u in Set.Ioi (0:ℝ),
        ENNReal.ofReal (Real.exp (-r*(u-c/u)^2)))
        ≤ ENNReal.ofReal (Real.sqrt (Real.pi/r)) := by
      rw [hwsub]
      exact le_add_of_nonneg_right zero_le
    exact ne_of_lt (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)
  have hTR := congrArg ENNReal.toReal hwsub
  rw [ENNReal.toReal_add hKfin hKfin,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hTR
  have hTK : (∫⁻ u in Set.Ioi (0:ℝ),
      ENNReal.ofReal (Real.exp (-r*(u-c/u)^2))).toReal
      = Real.sqrt (Real.pi/r)/2 := by
    linarith
  have hKval : ∫⁻ u in Set.Ioi (0:ℝ),
      ENNReal.ofReal (Real.exp (-r*(u-c/u)^2))
      = ENNReal.ofReal (Real.sqrt (Real.pi/r)/2) := by
    have h := ENNReal.ofReal_toReal hKfin
    rw [hTK] at h
    exact h.symm
  rw [key_sub_sq, hK, hKval,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

private lemma key_lintegral {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) :
    ∫⁻ v in Set.Ioi (0:ℝ), ENNReal.ofReal ((v ^ ((-1/2 : ℝ))) * Real.exp (-(r*v) - b/v))
      = ENNReal.ofReal (Real.sqrt (Real.pi/r) * Real.exp (-2*Real.sqrt (r*b))) := by
  rcases eq_or_lt_of_le hb with rfl | hb'
  · exact key_lintegral_zero hr
  · exact key_lintegral_pos hr hb'

private lemma integrable_key {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) :
    Integrable (fun v => (v ^ ((-1/2 : ℝ))) * Real.exp (-(r*v) - b/v))
      (volume.restrict (Set.Ioi 0)) := by
  have hmeas_f : Measurable (fun v : ℝ =>
      (v ^ ((-1/2 : ℝ))) * Real.exp (-(r*v) - b/v)) := by
    fun_prop
  have h0 := integrableOn_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ) < 1/2 by norm_num) hr
  rw [show (1/2 : ℝ) - 1 = -1/2 by norm_num] at h0
  have h0' : Integrable (fun x : ℝ => x ^ ((-1/2 : ℝ)) * Real.exp (-(r*x)))
      (volume.restrict (Set.Ioi 0)) := h0
  refine Integrable.mono' h0' hmeas_f.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  simp only [Set.mem_Ioi] at hv
  have hnn1 : (0:ℝ) ≤ (v ^ ((-1/2 : ℝ))) * Real.exp (-(r*v) - b/v) :=
    mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn1]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hv.le _)
  apply Real.exp_le_exp.mpr
  have h1 : (0:ℝ) ≤ b/v := div_nonneg hb hv.le
  linarith

private lemma key_integral_real {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) :
    ∫ v in Set.Ioi (0:ℝ), (v ^ ((-1/2 : ℝ))) * Real.exp (-(r*v) - b/v)
      = Real.sqrt (Real.pi/r) * Real.exp (-2*Real.sqrt (r*b)) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)]
      (fun v => (v ^ ((-1/2 : ℝ))) * Real.exp (-(r*v) - b/v)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    simp only [Set.mem_Ioi] at hv
    exact mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_pos _).le
  have hint : Integrable (fun v => (v ^ ((-1/2 : ℝ))) * Real.exp (-(r*v) - b/v))
      (volume.restrict (Set.Ioi 0)) := integrable_key hr hb
  have h := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [key_lintegral hr hb] at h
  have hint_nonneg : 0 ≤ ∫ v in Set.Ioi (0:ℝ),
      (v ^ ((-1/2 : ℝ))) * Real.exp (-(r*v) - b/v) :=
    integral_nonneg_of_ae hnn
  have hnn2 : 0 ≤ Real.sqrt (Real.pi/r) * Real.exp (-2*Real.sqrt (r*b)) := by positivity
  have hT := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal hint_nonneg, ENNReal.toReal_ofReal hnn2] at hT
  exact hT

private lemma mlap_exp_eq {Q : ℝ} (hQ : 0 ≤ Q) :
    -2*Real.sqrt ((1/8 : ℝ)*(Q/2)) = -Real.sqrt Q/2 := by
  have h16 : Real.sqrt (16:ℝ) = 4 := by
    rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : Real.sqrt ((1/8 : ℝ)*(Q/2)) = Real.sqrt Q/4 := by
    rw [show (1/8 : ℝ)*(Q/2) = Q/16 by ring, Real.sqrt_div hQ]
    rw [h16]
  rw [h1]
  ring

private lemma mlap_const_eq (T : ℕ) (hT : 1 ≤ T)
    (S : Matrix (Fin T) (Fin T) ℝ) (hS : S.PosDef) :
    (((1/8 : ℝ)^(((T:ℝ)+1)/2)/Real.Gamma (((T:ℝ)+1)/2))
      * (((Real.sqrt (2*Real.pi))^T)⁻¹ * (Real.sqrt S.det)⁻¹))
      * Real.sqrt (Real.pi/(1/8))
      = ((T:ℝ)*Real.Gamma ((T:ℝ)/2))
        / (Real.sqrt S.det * Real.pi^((T:ℝ)/2) * Real.Gamma (1+(T:ℝ)) * (2:ℝ)^(1+T)) := by
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  have hT0 : (T:ℝ) ≠ 0 := ne_of_gt hTpos
  have ha : (0:ℝ) < ((T:ℝ)+1)/2 := by positivity
  have hGa : Real.Gamma (((T:ℝ)+1)/2) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGT1 : Real.Gamma (1+(T:ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity : (0:ℝ) < 1+(T:ℝ))).ne'
  have hGT : Real.Gamma (T:ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hTpos).ne'
  have hD : Real.sqrt S.det ≠ 0 := (Real.sqrt_pos.2 hS.det_pos).ne'
  have hpi : Real.pi^((T:ℝ)/2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have h2mon : ((2:ℝ)^(1+T)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hdup := Real.Gamma_mul_Gamma_add_half_of_pos (show (0:ℝ) < (T:ℝ)/2 by positivity)
  rw [show (T:ℝ)/2 + 1/2 = ((T:ℝ)+1)/2 by ring,
    show 2*((T:ℝ)/2) = (T:ℝ) by ring] at hdup
  have hGadd : Real.Gamma (1+(T:ℝ)) = (T:ℝ)*Real.Gamma (T:ℝ) := by
    rw [add_comm]
    exact Real.Gamma_add_one hT0
  have hrpow : ((1/8 : ℝ)^(((T:ℝ)+1)/2))
      = (2:ℝ)^(-((3:ℝ)*(((T:ℝ)+1)/2))) := by
    rw [show (1/8:ℝ) = (8:ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      show (8:ℝ) = (2:ℝ)^(3:ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1
  have hC1 : (((Real.sqrt (2*Real.pi))^T)⁻¹)
      = (2:ℝ)^(-((1/2:ℝ)*(T:ℝ))) * Real.pi^(-((1/2:ℝ)*(T:ℝ))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by positivity) (by positivity), mul_inv,
      ← Real.rpow_neg (by positivity), ← Real.rpow_neg (by positivity)]
  have hSqrt : Real.sqrt (Real.pi/(1/8))
      = (2:ℝ)^(((3:ℝ)*(1/2))) * Real.pi^((1/2:ℝ)) := by
    rw [show Real.pi/(1/8) = 8*Real.pi by ring, Real.sqrt_eq_rpow,
      Real.mul_rpow (by norm_num) (by positivity),
      show (8:ℝ) = (2:ℝ)^(3:ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    congr 1
  have hDne : Real.sqrt S.det * Real.pi^((T:ℝ)/2) * Real.Gamma (1+(T:ℝ)) * (2:ℝ)^(1+T) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hD hpi) hGT1) h2mon
  have h2pos : (0:ℝ) < 2 := by norm_num
  rw [eq_div_iff hDne, hrpow, hC1, hSqrt, hGadd, ← Real.rpow_natCast, Nat.cast_add,
    Nat.cast_one]
  rw [show (((((2:ℝ)^(-((3:ℝ)*(((T:ℝ)+1)/2)))/Real.Gamma (((T:ℝ)+1)/2))
      * (((2:ℝ)^(-((1/2:ℝ)*(T:ℝ))) * Real.pi^(-((1/2:ℝ)*(T:ℝ)))) * (Real.sqrt S.det)⁻¹))
      * ((2:ℝ)^(((3:ℝ)*(1/2))) * Real.pi^((1/2:ℝ))))
      * (((Real.sqrt S.det * Real.pi^((T:ℝ)/2)) * ((T:ℝ)*Real.Gamma (T:ℝ)))
        * (2:ℝ)^(1+(T:ℝ))))
      = (((2:ℝ)^(-((3:ℝ)*(((T:ℝ)+1)/2))) * (2:ℝ)^(-((1/2:ℝ)*(T:ℝ)))
        * (2:ℝ)^(((3:ℝ)*(1/2))) * (2:ℝ)^(1+(T:ℝ))))
        * ((Real.pi^(-((1/2:ℝ)*(T:ℝ))) * Real.pi^((1/2:ℝ)) * Real.pi^((T:ℝ)/2))
          * (((Real.Gamma (((T:ℝ)+1)/2))⁻¹ * (T:ℝ) * Real.Gamma (T:ℝ))
            * ((Real.sqrt S.det)⁻¹ * Real.sqrt S.det))) from by ring,
    inv_mul_cancel₀ hD, mul_one,
    ← Real.rpow_add h2pos, ← Real.rpow_add h2pos, ← Real.rpow_add h2pos,
    ← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos]
  have hE2 : (((-((3:ℝ)*(((T:ℝ)+1)/2)) + -((1/2:ℝ)*(T:ℝ))) + ((3:ℝ)*(1/2)))
      + (1+(T:ℝ))) = 1-(T:ℝ) := by ring
  have hEπ : ((-((1/2:ℝ)*(T:ℝ)) + (1/2:ℝ)) + ((T:ℝ)/2)) = (1/2:ℝ) := by ring
  rw [hE2, hEπ, ← Real.sqrt_eq_rpow]
  rw [show (2:ℝ)^(1-(T:ℝ)) * (Real.sqrt Real.pi
      * ((Real.Gamma (((T:ℝ)+1)/2))⁻¹ * (T:ℝ) * Real.Gamma (T:ℝ)))
      = ((2:ℝ)^(1-(T:ℝ)) * Real.sqrt Real.pi * (T:ℝ) * Real.Gamma (T:ℝ))
        / Real.Gamma (((T:ℝ)+1)/2) from by ring,
    div_eq_iff hGa]
  linear_combination (-(T:ℝ)) * hdup

private lemma hsqrt_pow {T : ℕ} (S : Matrix (Fin T) (Fin T) ℝ) {v : ℝ} (hv : 0 < v) :
    Real.sqrt (v ^ T * S.det) = v ^ ((T:ℝ)/2) * Real.sqrt S.det := by
  have hT : (0:ℝ) ≤ (v^T : ℝ) := pow_nonneg hv.le _
  rw [Real.sqrt_mul hT, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hv.le]
  have hexp : (T:ℝ)*(1/2) = (T:ℝ)/2 := by ring
  rw [hexp]

private lemma mixDensityReal_nonneg (T : ℕ) (S : Matrix (Fin T) (Fin T) ℝ)
    (v : ℝ) (β : EuclideanSpace ℝ (Fin T)) :
    0 ≤ mixDensityReal T S v β := by
  unfold mixDensityReal
  positivity

private lemma hfactor (T : ℕ) (S : Matrix (Fin T) (Fin T) ℝ)
    {v : ℝ} (hv : 0 < v) (β : EuclideanSpace ℝ (Fin T)) :
    ((1/8:ℝ)^(((T:ℝ)+1)/2)/Real.Gamma (((T:ℝ)+1)/2) * v^(((T:ℝ)+1)/2 - 1)
      * Real.exp (-((1/8:ℝ)*v)) * (mixDensityReal T S v β))
    = ((((Real.sqrt (2*Real.pi))^T)⁻¹ * (1/8:ℝ)^(((T:ℝ)+1)/2)/Real.Gamma (((T:ℝ)+1)/2)
      * (Real.sqrt S.det)⁻¹)
    * ((v^((-1/2:ℝ))) * Real.exp (-((1/8:ℝ)*v) - ((ofLp β ⬝ᵥ S⁻¹ *ᵥ ofLp β)/2)/v))) := by
  have hdiv : ((ofLp β ⬝ᵥ S⁻¹ *ᵥ ofLp β)/2 : ℝ)/v
      = ((ofLp β ⬝ᵥ S⁻¹ *ᵥ ofLp β)/2)*v⁻¹ := div_eq_mul_inv _ _
  unfold mixDensityReal
  rw [hsqrt_pow S hv, mul_inv, ← Real.rpow_neg hv.le]
  rw [show ((1/8:ℝ)^(((T:ℝ)+1)/2)/Real.Gamma (((T:ℝ)+1)/2) * v^(((T:ℝ)+1)/2 - 1)
      * Real.exp (-((1/8:ℝ)*v)))
    * ((((Real.sqrt (2*Real.pi))^T)⁻¹ * (v^(-((T:ℝ)/2)) * (Real.sqrt S.det)⁻¹))
      * Real.exp (-(v⁻¹ * (ofLp β ⬝ᵥ S⁻¹ *ᵥ ofLp β)) / 2))
    = ((((Real.sqrt (2*Real.pi))^T)⁻¹ * (1/8:ℝ)^(((T:ℝ)+1)/2)/Real.Gamma (((T:ℝ)+1)/2)
      * (Real.sqrt S.det)⁻¹)
    * ((v^(((T:ℝ)+1)/2 - 1) * v^(-((T:ℝ)/2)))
      * ((Real.exp (-((1/8:ℝ)*v)) * Real.exp (-(v⁻¹ * (ofLp β ⬝ᵥ S⁻¹ *ᵥ ofLp β)) / 2)))))
    from by ring,
    ← Real.rpow_add hv, ← Real.exp_add]
  rw [show ((((T:ℝ)+1)/2 - 1)) + (-((T:ℝ)/2)) = (-1/2 : ℝ) by ring,
    show (-((1/8:ℝ)*v)) + ((-(v⁻¹ * (ofLp β ⬝ᵥ S⁻¹ *ᵥ ofLp β))) / 2)
      = (-((1/8:ℝ)*v) - ((ofLp β ⬝ᵥ S⁻¹ *ᵥ ofLp β)/2)/v) from by rw [hdiv]; ring]

private lemma inner_eq_mlap (T : ℕ) (hT : 1 ≤ T) (S : Matrix (Fin T) (Fin T) ℝ) (hS : S.PosDef)
    (β : EuclideanSpace ℝ (Fin T)) :
    (∫⁻ v, gammaPDF (((T:ℝ)+1)/2) (1/8) v * ENNReal.ofReal (mixDensityReal T S v β) ∂volume)
      = ENNReal.ofReal (multivariateLaplacePDFReal T S β) := by
  have ha : 0 < ((T:ℝ)+1)/2 := by positivity
  have hr : (0:ℝ) < 1/8 := by norm_num
  have hQ : 0 ≤ ofLp β ⬝ᵥ S⁻¹ *ᵥ ofLp β := quadForm_nonneg hS β
  have hbQ : (0:ℝ) ≤ (ofLp β ⬝ᵥ S⁻¹ *ᵥ ofLp β)/2 := div_nonneg hQ (by norm_num)
  have hvan : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0:ℝ))ᶜ),
      gammaPDF (((T:ℝ)+1)/2) (1/8) v * ENNReal.ofReal (mixDensityReal T S v β) = 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.compl)] with v hv
    simp only [Set.mem_compl_iff, Set.mem_Ioi, not_lt] at hv
    rcases hv.eq_or_lt with rfl | hneg
    · have hT0 : T ≠ 0 := by omega
      have hmix0 : mixDensityReal T S 0 β = 0 := by
        unfold mixDensityReal
        rw [zero_pow hT0, zero_mul, Real.sqrt_zero, _root_.inv_zero, mul_zero, zero_mul]
      rw [hmix0, ENNReal.ofReal_zero, mul_zero]
    · rw [gammaPDF_of_neg hneg, zero_mul]
  rw [← lintegral_add_compl _ measurableSet_Ioi, lintegral_congr_ae hvan, lintegral_zero, add_zero]
  have hFIoi : ∀ᵐ v ∂(volume.restrict (Set.Ioi 0)),
      gammaPDF (((T:ℝ)+1)/2) (1/8) v * ENNReal.ofReal (mixDensityReal T S v β)
      = ENNReal.ofReal ((1/8:ℝ)^(((T:ℝ)+1)/2)/Real.Gamma (((T:ℝ)+1)/2) * v^(((T:ℝ)+1)/2 - 1)
        * Real.exp (-((1/8:ℝ)*v)) * (mixDensityReal T S v β)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    simp only [Set.mem_Ioi] at hv
    rw [gammaPDF_of_nonneg hv.le, ← ENNReal.ofReal_mul' (mixDensityReal_nonneg T S v β)]
  rw [lintegral_congr_ae hFIoi]
  have hInt : Integrable (fun v => (1/8:ℝ)^(((T:ℝ)+1)/2)/Real.Gamma (((T:ℝ)+1)/2)
      * v^(((T:ℝ)+1)/2 - 1) * Real.exp (-((1/8:ℝ)*v)) * mixDensityReal T S v β)
      (volume.restrict (Set.Ioi 0)) := by
    apply Integrable.congr ((integrable_key hr hbQ).const_mul
      ((((Real.sqrt (2*Real.pi))^T)⁻¹ * (1/8:ℝ)^(((T:ℝ)+1)/2)/Real.Gamma (((T:ℝ)+1)/2)
      * (Real.sqrt S.det)⁻¹))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    simp only [Set.mem_Ioi] at hv
    exact (hfactor T S hv β).symm
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] (fun v => (1/8:ℝ)^(((T:ℝ)+1)/2)
      /Real.Gamma (((T:ℝ)+1)/2) * v^(((T:ℝ)+1)/2 - 1) * Real.exp (-((1/8:ℝ)*v))
      * mixDensityReal T S v β) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    simp only [Set.mem_Ioi] at hv
    apply mul_nonneg
    · apply mul_nonneg
      · apply mul_nonneg
        · exact div_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.Gamma_pos_of_pos ha).le
        · exact Real.rpow_nonneg hv.le _
      · exact (Real.exp_pos _).le
    · exact mixDensityReal_nonneg T S v β
  have hconv := ofReal_integral_eq_lintegral_ofReal hInt hnn
  rw [← hconv]
  congr 1
  have hae : (fun v => (1/8:ℝ)^(((T:ℝ)+1)/2)/Real.Gamma (((T:ℝ)+1)/2) * v^(((T:ℝ)+1)/2 - 1)
      * Real.exp (-((1/8:ℝ)*v)) * mixDensityReal T S v β)
      =ᵐ[volume.restrict (Set.Ioi 0)] (fun v => (((Real.sqrt (2*Real.pi))^T)⁻¹
      * (1/8:ℝ)^(((T:ℝ)+1)/2)/Real.Gamma (((T:ℝ)+1)/2) * (Real.sqrt S.det)⁻¹)
      * ((v^((-1/2:ℝ))) * Real.exp (-((1/8:ℝ)*v) - ((ofLp β ⬝ᵥ S⁻¹ *ᵥ ofLp β)/2)/v))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    simp only [Set.mem_Ioi] at hv
    exact hfactor T S hv β
  rw [integral_congr_ae hae, integral_const_mul, key_integral_real hr hbQ]
  unfold multivariateLaplacePDFReal
  rw [mlap_exp_eq hQ, ← mul_assoc, ← mlap_const_eq T hT S hS]
  ring

private lemma measurable_mix_slice (T : ℕ) (S : Matrix (Fin T) (Fin T) ℝ) (v : ℝ) :
    Measurable (fun β : EuclideanSpace ℝ (Fin T) => ENNReal.ofReal (mixDensityReal T S v β)) := by
  unfold mixDensityReal
  fun_prop

private lemma measurable_gamma_mix_slice (T : ℕ) (S : Matrix (Fin T) (Fin T) ℝ)
    (β : EuclideanSpace ℝ (Fin T)) :
    Measurable (fun v : ℝ => gammaPDF (((T:ℝ)+1)/2) (1/8) v
      * ENNReal.ofReal (mixDensityReal T S v β)) := by
  unfold gammaPDF mixDensityReal
  fun_prop

private lemma measurable_joint_G (T : ℕ) (S : Matrix (Fin T) (Fin T) ℝ)
    (g : EuclideanSpace ℝ (Fin T) → ENNReal) (hg : Measurable g) :
    Measurable (Function.uncurry
      (fun β v => g β * ENNReal.ofReal (mixDensityReal T S v β))) := by
  have h : Function.uncurry (fun β v => g β * ENNReal.ofReal (mixDensityReal T S v β))
      = fun p : EuclideanSpace ℝ (Fin T) × ℝ =>
        g p.1 * ENNReal.ofReal (mixDensityReal T S p.2 p.1) := rfl
  rw [h]
  unfold mixDensityReal
  fun_prop

private lemma measurable_joint (T : ℕ) (S : Matrix (Fin T) (Fin T) ℝ)
    (g : EuclideanSpace ℝ (Fin T) → ENNReal) (hg : Measurable g) :
    Measurable (Function.uncurry (fun v β => gammaPDF (((T:ℝ)+1)/2) (1/8) v
      * (g β * ENNReal.ofReal (mixDensityReal T S v β)))) := by
  have h : Function.uncurry (fun v β => gammaPDF (((T:ℝ)+1)/2) (1/8) v
      * (g β * ENNReal.ofReal (mixDensityReal T S v β)))
      = fun p : ℝ × EuclideanSpace ℝ (Fin T) => gammaPDF (((T:ℝ)+1)/2) (1/8) p.1
        * (g p.2 * ENNReal.ofReal (mixDensityReal T S p.1 p.2)) := rfl
  rw [h]
  unfold gammaPDF mixDensityReal
  fun_prop

private lemma prior_eq_withDensity (T : ℕ) (hT : 1 ≤ T)
    (S : Matrix (Fin T) (Fin T) ℝ) (hS : S.PosDef) :
    multivariateLaplacePrior T S =
      volume.withDensity (fun β => ENNReal.ofReal (multivariateLaplacePDFReal T S β)) := by
  have ha : 0 < ((T:ℝ)+1)/2 := by positivity
  have hr : (0:ℝ) < 1/8 := by norm_num
  have hbind : AEMeasurable (fun v : ℝ => multivariateGaussian (ι := Fin T) 0 (v • S))
      (gammaMeasure (((T:ℝ)+1)/2) (1/8)) :=
    (measurable_multivariateGaussian.comp
      (measurable_const.prodMk (measurable_id.smul measurable_const))).aemeasurable
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  unfold multivariateLaplacePrior
  rw [Measure.lintegral_bind hbind hg.aemeasurable]
  have hgauss : ∀ᵐ v ∂(gammaMeasure (((T:ℝ)+1)/2) (1/8)),
      (∫⁻ β, g β ∂(multivariateGaussian 0 (v • S)))
      = ∫⁻ β, g β * ENNReal.ofReal (mixDensityReal T S v β) ∂volume := by
    filter_upwards [ae_pos_gammaMeasure] with v hv
    rw [MetaMathlibExt.multivariateGaussian_eq_withDensity 0 (hS.smul hv)]
    have hdens : (fun x => ENNReal.ofReal
        (MetaMathlibExt.multivariateGaussianPDFReal 0 (v • S) x))
        = fun β => ENNReal.ofReal (mixDensityReal T S v β) := by
      funext β
      rw [mixDensityReal_eq_gauss T S hS hv β]
    rw [hdens, lintegral_withDensity_eq_lintegral_mul _ (measurable_mix_slice T S v) hg]
    refine lintegral_congr_ae (ae_of_all _ fun β => ?_)
    change ENNReal.ofReal (mixDensityReal T S v β) * g β
      = g β * ENNReal.ofReal (mixDensityReal T S v β)
    rw [mul_comm]
  have hInner : Measurable
      (fun v => ∫⁻ β, g β * ENNReal.ofReal (mixDensityReal T S v β) ∂volume) :=
    (measurable_joint_G T S g hg).lintegral_prod_left
  rw [lintegral_congr_ae hgauss, gammaMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaPDF _ _) hInner]
  have hpush : ∀ᵐ v ∂volume, (gammaPDF (((T:ℝ)+1)/2) (1/8) * fun v => ∫⁻ β,
      g β * ENNReal.ofReal (mixDensityReal T S v β) ∂volume) v
      = ∫⁻ β, gammaPDF (((T:ℝ)+1)/2) (1/8) v
        * (g β * ENNReal.ofReal (mixDensityReal T S v β)) ∂volume := by
    filter_upwards with v
    exact (lintegral_const_mul _ (hg.mul (measurable_mix_slice T S v))).symm
  rw [lintegral_congr_ae hpush, lintegral_lintegral_swap (measurable_joint T S g hg).aemeasurable]
  have hfac : ∀ᵐ β ∂volume, (∫⁻ v, gammaPDF (((T:ℝ)+1)/2) (1/8) v
      * (g β * ENNReal.ofReal (mixDensityReal T S v β)) ∂volume)
      = g β * (∫⁻ v, gammaPDF (((T:ℝ)+1)/2) (1/8) v
        * ENNReal.ofReal (mixDensityReal T S v β) ∂volume) := by
    filter_upwards with β
    rw [← lintegral_const_mul _ (measurable_gamma_mix_slice T S β)]
    refine lintegral_congr_ae (ae_of_all _ fun v => ?_)
    change gammaPDF (((T:ℝ)+1)/2) (1/8) v * (g β * ENNReal.ofReal (mixDensityReal T S v β))
      = g β * (gammaPDF (((T:ℝ)+1)/2) (1/8) v * ENNReal.ofReal (mixDensityReal T S v β))
    rw [← mul_assoc, mul_left_comm, mul_assoc]
  rw [lintegral_congr_ae hfac]
  have hmlap : Measurable (fun β : EuclideanSpace ℝ (Fin T) =>
      ENNReal.ofReal (multivariateLaplacePDFReal T S β)) := by
    unfold multivariateLaplacePDFReal
    fun_prop
  have hinner : ∀ᵐ β ∂volume, g β * (∫⁻ v, gammaPDF (((T:ℝ)+1)/2) (1/8) v
      * ENNReal.ofReal (mixDensityReal T S v β) ∂volume)
      = ((fun β => ENNReal.ofReal (multivariateLaplacePDFReal T S β)) * g) β := by
    filter_upwards with β
    rw [inner_eq_mlap T hT S hS β]
    exact mul_comm _ _
  rw [lintegral_congr_ae hinner,
    ← lintegral_withDensity_eq_lintegral_mul _ hmlap hg]

/-- **Multivariate Laplace prior as a normal scale mixture.** Let `T ≥ 1` and `S` be a `T × T`
positive definite scale matrix with zero-mean multivariate Laplace density
`T·Γ(T/2)/(|S|^{1/2}·π^{T/2}·Γ(1+T)·2^{1+T})·exp(-√(βᵀS⁻¹β)/2)`. If
`v ~ Gamma(shape (T+1)/2, rate 1/8)` and `β ∣ v ~ N_T(0, v·S)`, then `β` has that density;
moreover `E[β] = 0`, `Var(β) = 4(T+1)·S`, and for `T = 1` the density is the double-exponential
`(2√(4S))⁻¹·exp(-|β|/√(4S))` with variance `8S`, the single-trait Bayesian LASSO prior.
Gianola–Fernando, Genetics 214 (2020), Equations (7)–(13),
https://doi.org/10.1534/genetics.119.302934. -/
public theorem multivariateLaplace_normalScaleMixture (T : ℕ) (hT : 1 ≤ T)
    (S : Matrix (Fin T) (Fin T) ℝ) (hS : S.PosDef) :
  (multivariateLaplacePrior T S =
    volume.withDensity
      (fun β => ENNReal.ofReal (multivariateLaplacePDFReal T S β))) ∧
  ((∫ β, β ∂multivariateLaplacePrior T S) = 0) ∧
  (∀ i j, ProbabilityTheory.covariance (fun β => β i) (fun β => β j)
    (multivariateLaplacePrior T S) = 4 * ((T : ℝ) + 1) * S i j) ∧
  (∀ (S₁ : Matrix (Fin 1) (Fin 1) ℝ) (_ : S₁.PosDef) (β₁ : EuclideanSpace ℝ (Fin 1)),
    multivariateLaplacePDFReal 1 S₁ β₁ =
      (1 / (2 * Real.sqrt (4 * S₁ 0 0))) *
        Real.exp (-|β₁ 0| / Real.sqrt (4 * S₁ 0 0))) ∧
  (∀ (S₁ : Matrix (Fin 1) (Fin 1) ℝ) (_ : S₁.PosDef),
    ProbabilityTheory.variance (fun β => β 0) (multivariateLaplacePrior 1 S₁) =
      8 * S₁ 0 0)
    := by
  refine ⟨?_, prior_mean T S hS, prior_covariance T S hS, scalar_density, ?_⟩
  · exact prior_eq_withDensity T hT S hS
  · intro S₁ hS₁
    rw [← covariance_self (by fun_prop)]
    convert prior_covariance 1 S₁ hS₁ 0 0 using 1; norm_num
