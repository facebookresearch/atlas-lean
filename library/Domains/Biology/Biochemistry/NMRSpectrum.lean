/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biochemistry.NMRWaveletPrior
public import MathlibExt.Probability.Distributions.LogNormal
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Template regression and wavelet residuals for NMR spectra

The input catalogue specifies the multiplets and their peak offsets and weights. The
analysis transform is supplied, not estimated. The regression law below works for every
orthonormal discrete wavelet transform, in particular an orthonormal symlet-6 transform.
The normalization in `waveletPrior_proper` needs only a linear synthesis map.

Source: W. Astle, M. De Iorio, S. Richardson and D. Stephens, *A Bayesian Model of NMR
Spectra for the Deconvolution and Quantification of Metabolites in Complex Biological
Mixtures*, arXiv:1105.2204, §2 (not read; unverified).
-/

open MeasureTheory ProbabilityTheory WithLp
open scoped NNReal ENNReal Matrix

namespace Domains.Biology.Biochemistry.NMRSpectrum

@[expose] public noncomputable section

variable {m n p : ℕ}

/-- A multiplet contains a proton count, a central chemical shift and a finite list of
(weight, offset) pairs fixed by its type and coupling constants. -/
structure Multiplet where
  /-- Proton count. -/
  protons : ℕ
  /-- Central chemical shift. -/
  shift : ℝ
  /-- Relative peak weights and their offsets from the central shift. -/
  peaks : List (ℝ≥0 × ℝ)

/-- A multiplet at a relative shift `δ`, before scaling by its proton count. All peaks
use the same Lorentzian half-width `γ` (positive in the model; zero yields a zero profile). -/
def Multiplet.profile (u : Multiplet) (γ : ℝ≥0) (δ : ℝ) : ℝ :=
  (u.peaks.map fun v => v.1 * cauchyPDFReal v.2 γ δ).sum

/-- The template of a metabolite is the sum of its shifted, proton-weighted multiplets. -/
def template (us : List Multiplet) (γ : ℝ≥0) (δ : ℝ) : ℝ :=
  (us.map fun u => (u.protons : ℝ) * u.profile γ (δ - u.shift)).sum

/-- Sample each template at each measured chemical shift to form the design matrix. -/
def design (catalogue : Fin m → List Multiplet) (γ : ℝ≥0) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j => template (catalogue j) γ (x i)

/-- An orthonormal analysis transform in ordinary coordinate vectors. Its inverse
synthesizes the uncatalogued signal `ξ` from `θ`. -/
def transform (W : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p)) :
    (Fin n → ℝ) ≃L[ℝ] (Fin p → ℝ) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.trans
    (W.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin p) ℝ))

/-- Independent normal coordinates with means `μ` and common variance `1 / l`, where
`l` denotes the global precision. The model uses `l > 0`; `l = 0` gives point masses
by the convention `0⁻¹ = 0`. -/
def normalLaw (μ : Fin n → ℝ) (l : ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => gaussianReal (μ i) l⁻¹

/-- Given `T = design catalogue γ x` and concentrations proportional to `β ≥ 0`, the
sampled signal has mean `T β + V θ` with uncatalogued component `V θ`. -/
def spectrumLaw (T : Matrix (Fin n) (Fin m) ℝ) (V : (Fin p → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (β : Fin m → ℝ) (θ : Fin p → ℝ) (l : ℝ≥0) : Measure (Fin n → ℝ) :=
  normalLaw (T *ᵥ β + V θ) l

/-- The wavelet regression law with design `[W T, I]`, mean `W (T β) + θ` and independent
normal errors of variance `1 / l` at precision `l > 0`. -/
def regressionLaw (T : Matrix (Fin n) (Fin m) ℝ) (W : (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ))
    (β : Fin m → ℝ) (θ : Fin p → ℝ) (l : ℝ≥0) : Measure (Fin p → ℝ) :=
  normalLaw (W (T *ᵥ β) + θ) l

/-- The intensity at each shift has the corresponding template-plus-residual mean,
and the intensities are independent conditional on the model parameters and shifts. -/
theorem spectrum_coordinates (T : Matrix (Fin n) (Fin m) ℝ)
    (V : (Fin p → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (β : Fin m → ℝ) (θ : Fin p → ℝ) (l : ℝ≥0) :
    iIndepFun (fun i (y : Fin n → ℝ) => y i) (spectrumLaw T V β θ l) ∧
      ∀ i, (∫ y, y i ∂spectrumLaw T V β θ l) = (∑ j, T i j * β j) + V θ i := by
  let μ (i : Fin n) := gaussianReal ((T *ᵥ β + V θ) i) l⁻¹
  constructor
  · exact iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  · intro i
    change (∫ y, id (Function.eval i y) ∂Measure.pi μ) = _
    have hi := measurePreserving_eval μ i
    rw [← integral_map hi.measurable.aemeasurable measurable_id.aestronglyMeasurable, hi.map_eq]
    exact integral_id_gaussianReal

private theorem normalLaw_eq_map (μ : Fin n → ℝ) (l : ℝ≥0) :
    normalLaw μ l = (stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (fun z => μ + Real.sqrt (l⁻¹ : ℝ≥0) • z.ofLp) := by
  let s := Real.sqrt (l⁻¹ : ℝ≥0)
  let f (i : Fin n) (t : ℝ) := μ i + s * t
  have hf (i : Fin n) : Measurable (f i) := by unfold f; fun_prop
  have hpush (i : Fin n) : (gaussianReal 0 1).map (f i) = gaussianReal (μ i) l⁻¹ := by
    have hs : NNReal.mk (s ^ 2) (sq_nonneg s) = l⁻¹ := by
      ext
      exact Real.sq_sqrt (NNReal.coe_nonneg _)
    change (gaussianReal 0 1).map ((μ i + ·) ∘ (s * ·)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      hs, mul_zero, mul_one, gaussianReal_map_const_add, zero_add]
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  change normalLaw μ l = (Measure.pi fun _ : Fin n => gaussianReal 0 1).map
    (fun x i => f i (x i))
  rw [Measure.pi_map_pi (f := f) fun i => (hf i).aemeasurable]
  simp only [hpush, normalLaw]

/-- Transforming independent Gaussian intensities by an orthonormal wavelet analysis `W`
gives the regression law with unchanged noise variance. This holds for signed template
coefficients too, including when the noise variance is zero. -/
theorem map_spectrumLaw (T : Matrix (Fin n) (Fin m) ℝ)
    (W : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p))
    (β : Fin m → ℝ) (θ : Fin p → ℝ) (l : ℝ≥0) :
    (spectrumLaw T (transform W).symm.toLinearEquiv.toLinearMap β θ l).map (transform W) =
      regressionLaw T (transform W).toLinearEquiv.toLinearMap β θ l := by
  unfold spectrumLaw regressionLaw
  rw [normalLaw_eq_map, normalLaw_eq_map, ← stdGaussian_map W,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext z i
  simp only [Function.comp_apply, map_add, map_smul, ContinuousLinearEquiv.coe_toLinearEquiv,
    LinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- The likelihood cannot identify the decomposition. For any linear analysis map and
any nonempty catalogue, even with nonnegative concentrations there are distinct parameter
pairs with identical laws: adding to one concentration can be offset in the wavelet vector. -/
theorem regressionLaw_not_injective (T : Matrix (Fin n) (Fin m) ℝ)
    (W : (Fin n → ℝ) →ₗ[ℝ] (Fin p → ℝ)) (l : ℝ≥0) (hm : 0 < m) :
    ¬ Set.InjOn (fun z : (Fin m → ℝ) × (Fin p → ℝ) => regressionLaw T W z.1 z.2 l)
      {z | 0 ≤ z.1} := by
  intro hi
  let i : Fin m := ⟨0, hm⟩
  have he := hi (x₁ := (0, 0)) (x₂ := (Pi.single i 1, -W (T.col i)))
    (show 0 ≤ (0 : Fin m → ℝ) from le_rfl) (Pi.single_nonneg.mpr zero_le_one)
    (by simp [regressionLaw])
  simpa using congrArg (fun z => z.1 i) he

/-- The prior distinguishes decompositions that have the same likelihood. If one sampled
peak contributes positively to `T`, increasing that column's coefficient enough while
cancelling it in the residual leaves the regression law unchanged but takes the wavelet
density from positive to zero at fixed thresholds below `h`. This does not assert
uniqueness of a posterior estimate. -/
theorem prior_distinguishes (H : Hyperparameters p) (T : Matrix (Fin n) (Fin m) ℝ)
    (W : (Fin n → ℝ) ≃L[ℝ] (Fin p → ℝ)) (i : Fin n) (j : Fin m) (ht : 0 < T i j) :
    let τ := fun _ : Fin n => H.h - 1
    let V := W.symm.toLinearEquiv.toLinearMap
    let R := regressionLaw T W.toLinearEquiv.toLinearMap
    ∃ β : Fin m → ℝ, ∃ θ : Fin p → ℝ, 0 ≤ β ∧ β ≠ 0 ∧ R 0 0 1 = R β θ 1 ∧
      0 < priorKernel H V ((1, 1), 0, τ) ∧ priorKernel H V ((1, 1), θ, τ) = 0 := by
  intro τ V R
  let t := (2 - H.h) / T i j
  have ht' : 0 < t := div_pos (by linarith [H.hh]) ht
  let β : Fin m → ℝ := t • Pi.single j 1
  have hval : (T *ᵥ β) i = 2 - H.h := by
    rw [show β = t • Pi.single j (1 : ℝ) from rfl, Matrix.mulVec_smul,
      Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul]
    exact div_mul_cancel₀ _ ht.ne'
  refine ⟨β, -W (T *ᵥ β), smul_nonneg ht'.le (Pi.single_nonneg.mpr zero_le_one), ?_, ?_, ?_, ?_⟩
  · intro h
    rw [h, Matrix.mulVec_zero, Pi.zero_apply] at hval
    linarith [H.hh]
  · simp [R, regressionLaw]
  · rw [priorKernel, Set.indicator_of_mem (by
      refine ⟨⟨one_pos, fun _ => one_pos⟩, fun k => ?_⟩
      simp only [map_zero, Pi.zero_apply, τ]
      constructor <;> linarith [H.hh])]
    simp only [Pi.one_apply, Real.one_rpow, one_mul]
    exact mul_pos (Finset.prod_pos fun _ _ => Real.exp_pos _) (Real.exp_pos _)
  · rw [priorKernel, Set.indicator_of_notMem]
    rintro ⟨_, h⟩
    have hi : H.h - 1 ≤ W.symm (-W (T *ᵥ β)) i := (h i).1
    rw [map_neg, W.symm_apply_apply, Pi.neg_apply, hval] at hi
    linarith

/-- For strictly positive precisions `s i`, independent normal priors with means `e i` and
variances `1 / s i`, each conditioned on nonnegativity, and an independent log-normal
half-width with log-mean `u` and log-variance `v`. -/
def templatePrior (e : Fin m → ℝ) (s : Fin m → ℝ≥0) (u : ℝ) (v : ℝ≥0) :
    Measure ((Fin m → ℝ) × ℝ) :=
  (Measure.pi fun i => (gaussianReal (e i) (s i)⁻¹)[|Set.Ici 0]).prod (logNormalMeasure u v)

/-- With positive concentration precisions, the prior gives nonnegative concentrations and
positive width almost surely. Its product with the joint wavelet prior for any finite linear
synthesis `V` is a probability measure. -/
theorem prior_isProbabilityMeasure (e : Fin m → ℝ) (s : Fin m → ℝ≥0) (hs : ∀ i, 0 < s i)
    (u : ℝ) (v : ℝ≥0) (H : Hyperparameters p) (V : (Fin p → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    (∀ᵐ z ∂templatePrior e s u v, 0 ≤ z.1 ∧ 0 < z.2) ∧
      IsProbabilityMeasure ((templatePrior e s u v).prod (waveletPrior H V)) := by
  let μ (i : Fin m) := (gaussianReal (e i) (s i)⁻¹)[|Set.Ici 0]
  have : ∀ i, IsProbabilityMeasure (μ i) := by
    intro i
    apply cond_isProbabilityMeasure
    intro h
    have hvol := gaussianReal_absolutelyContinuous' (e i) (inv_ne_zero (hs i).ne') h
    rw [Real.volume_Ici] at hvol
    exact ENNReal.top_ne_zero hvol
  have hβ : ∀ᵐ β ∂Measure.pi μ, ∀ i, 0 ≤ β i := by
    refine ae_all_iff.mpr fun i => ?_
    exact (measurePreserving_eval μ i).quasiMeasurePreserving.ae
      (p := fun x : ℝ => x ∈ Set.Ici 0) (ae_cond_mem measurableSet_Ici)
  have hγ : ∀ᵐ γ ∂logNormalMeasure u v, 0 < γ := by
    rw [ae_iff]
    simpa only [not_lt, Set.Iic_def] using logNormalMeasure_Iic_zero u v
  have := (waveletPrior_proper H V).2.2.2
  change (∀ᵐ z ∂(Measure.pi μ).prod (logNormalMeasure u v), 0 ≤ z.1 ∧ 0 < z.2) ∧
    IsProbabilityMeasure (((Measure.pi μ).prod (logNormalMeasure u v)).prod (waveletPrior H V))
  exact ⟨(Measure.quasiMeasurePreserving_fst.ae hβ).and
    (Measure.quasiMeasurePreserving_snd.ae hγ), inferInstance⟩

end
end Domains.Biology.Biochemistry.NMRSpectrum
