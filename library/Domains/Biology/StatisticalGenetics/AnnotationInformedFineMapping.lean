/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.FineMapping
public import Mathlib.Order.Filter.Extr


/-!
# Annotation-informed hierarchical cis-eQTL fine-mapping

Effect-prior mixtures, annotation priors, gene likelihoods and posterior weights for the
zero-or-one cis-eQTN model.

Source: J.-B. Veyrieras et al., "High-resolution mapping of expression-QTLs yields insight into
human gene regulation", PLoS Genetics 4 (2008), e1000214, Methods, "Hierarchical Model", Equations
(2)–(10), and "Posterior Probabilities", Equation (12),
https://doi.org/10.1371/journal.pgen.1000214.
-/

@[expose] public section

namespace WantedExt.Biology.AnnotationInformedFineMappingWanted

open MeasureTheory ProbabilityTheory Matrix WithLp MetaMathlibExt
open MathlibExt.Biology.StatisticalGenetics.FineMapping
open scoped NNReal

/-- A finite mixture of bivariate normal priors for the additive and dominance effects (a, d) of one
SNP: component r has weight `weights r` (non-negative, summing to 1), mean `mean r` and positive
semidefinite covariance `covariance r`. Veyrieras et al. (2008, Methods, "Bayesian Regression
Model") draw (a, d) from mixtures of normal distributions centred on 0; the means here are
arbitrary. -/
structure EffectPrior (M : ℕ) where
  weights : PriorWeights (Fin M)
  mean : Fin M → EuclideanSpace ℝ (Fin 2)
  covariance : Fin M → Matrix (Fin 2) (Fin 2) ℝ
  covariance_posSemidef : ∀ r, (covariance r).PosSemidef

/-- The n × 2 design matrix of one SNP: row i is (`g i`, 𝟙[`g i` = 1]), the number 0, 1 or 2 of
copies of the minor allele carried by individual i and the heterozygote indicator (Veyrieras et al.
2008, Methods, "Bayesian Regression Model"). -/
def design {n : ℕ} (g : Fin n → Fin 3) : Matrix (Fin n) (Fin 2) ℝ :=
  fun i q => if q = 0 then (g i).val else if g i = 1 then 1 else 0

/-- The mean expression vector given the effects b = (a, d) of one SNP: entry i is μ + a g_i + d
𝟙[g_i = 1], where μ is the mean expression of genotype 0 (Veyrieras et al. 2008, Methods, "Bayesian
Regression Model"). -/
noncomputable def expressionMean {n : ℕ} (μ : ℝ) (g : Fin n → Fin 3)
    (b : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 (fun i => μ + b 0 * (g i).val + b 1 * (if g i = 1 then 1 else 0))

/-- The likelihood of the expression vector y given the effects b = (a, d) of one SNP: the product
over individuals i of the normal density with mean `expressionMean μ g b i` and variance 1 / τ at
`y i`, the residuals being independent N(0, 1 / τ) (Veyrieras et al. 2008, Methods, "Bayesian
Regression Model"). At τ = 0 every factor is 0 (Lean's `0⁻¹ = 0` and Mathlib's zero-variance
density). -/
noncomputable def samplingLikelihood {n : ℕ} (τ : ℝ≥0) (μ : ℝ)
    (g : Fin n → Fin 3) (b : EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i, gaussianPDFReal (expressionMean μ g b i) τ⁻¹ (y i)

/-- The marginal likelihood of y when this SNP is the eQTN: ∑_r w_r ∫ `samplingLikelihood τ μ g b y`
dN(m_r, S_r)(b), the effects b = (a, d) integrated against the mixture prior A with weights w_r,
means m_r and covariances S_r, for fixed μ and τ (Veyrieras et al. 2008, Methods, "Bayesian
Regression Model"). -/
noncomputable def alternativeLikelihood {n M : ℕ} (τ : ℝ≥0) (μ : ℝ)
    (g : Fin n → Fin 3) (A : EffectPrior M) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ r, A.weights r * ∫ b, samplingLikelihood τ μ g b y
    ∂multivariateGaussian (A.mean r) (A.covariance r)

/-- The likelihood of y under the null hypothesis of no eQTN: the product over individuals i of the
normal density with mean μ and variance 1 / τ at `y i` (Veyrieras et al. 2008, Methods, "Bayesian
Regression Model"). -/
noncomputable def nullLikelihood {n : ℕ} (τ : ℝ≥0) (μ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i, gaussianPDFReal μ τ⁻¹ (y i)

/-- The Bayes factor of one SNP, `alternativeLikelihood τ μ g A y / nullLikelihood τ μ y`: the
likelihood when this SNP is the eQTN over the likelihood under the null (Veyrieras et al. 2008,
Methods, Eq. (3)); it is 0 when the null likelihood is 0 (Lean's `x / 0 = 0`). -/
noncomputable def bayesFactor {n M : ℕ} (τ : ℝ≥0) (μ : ℝ)
    (g : Fin n → Fin 3) (A : EffectPrior M) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  alternativeLikelihood τ μ g A y / nullLikelihood τ μ y

/-- The annotation score ∑_l λ_l 𝟙[δ_{jl}] of SNP j: the sum of the annotation effects `Λ l` over
the annotations l that SNP j carries (Veyrieras et al. 2008, Methods, "The Hierarchical Model"). -/
noncomputable def annotationScore {J L : ℕ} (Λ : Fin L → ℝ)
    (δ : Fin J → Fin L → Bool) (j : Fin J) : ℝ :=
  ∑ l, Λ l * (if δ j l then 1 else 0)

/-- The prior probability exp(η_j) / ∑_{j'} exp(η_{j'}) that SNP j is the eQTN of the gene given
that exactly one of its SNPs is, with η_j = `annotationScore Λ δ j`: a logistic model in the
annotation indicators (Veyrieras et al. 2008, Methods, "The Hierarchical Model"). -/
noncomputable def annotationPrior {J L : ℕ} (Λ : Fin L → ℝ)
    (δ : Fin J → Fin L → Bool) (j : Fin J) : ℝ :=
  Real.exp (annotationScore Λ δ j) / ∑ j', Real.exp (annotationScore Λ δ j')

/-- The prior weight of an eQTN state of the gene: `p0` for the null state `none` (no eQTN) and
`(1 - p0) * annotationPrior Λ δ j` for the state `some j` in which SNP j is the single eQTN
(Veyrieras et al. 2008, Methods, "The Hierarchical Model"). No range is assumed on `p0`. -/
noncomputable def stateWeight {J L : ℕ} (p0 : ℝ) (Λ : Fin L → ℝ)
    (δ : Fin J → Fin L → Bool) : Option (Fin J) → ℝ
  | none => p0
  | some j => (1 - p0) * annotationPrior Λ δ j

/-- The likelihood of y in an eQTN state: `nullLikelihood τ μ y` for `none` and
`alternativeLikelihood τ μ (g j) (A j) y` for `some j`, with SNP j's genotypes `g j` and effect
prior `A j`. -/
noncomputable def stateLikelihood {n J M : ℕ} (τ : ℝ≥0) (μ : ℝ)
    (g : Fin J → Fin n → Fin 3) (A : Fin J → EffectPrior M)
    (y : EuclideanSpace ℝ (Fin n)) : Option (Fin J) → ℝ
  | none => nullLikelihood τ μ y
  | some j => alternativeLikelihood τ μ (g j) (A j) y

/-- The likelihood of the gene's expression vector, ∑_s
`stateWeight p0 Λ δ s * stateLikelihood τ μ g A y s` over the states `none` and `some j`, that is p0
P₀(y) + (1 - p0) ∑_j π_j P_j(y) (Veyrieras et al. 2008, Methods, "The Hierarchical Model"). -/
noncomputable def geneLikelihood {n J L M : ℕ} (τ : ℝ≥0) (μ p0 : ℝ)
    (Λ : Fin L → ℝ) (δ : Fin J → Fin L → Bool)
    (g : Fin J → Fin n → Fin 3) (A : Fin J → EffectPrior M)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ s, stateWeight p0 Λ δ s * stateLikelihood τ μ g A y s

/-- The posterior weight of the eQTN state s given y,
`stateWeight p0 Λ δ s * stateLikelihood τ μ g A y s / geneLikelihood τ μ p0 Λ δ g A y`, for the null
state as well; it is 0 when the denominator is 0 (Lean's `x / 0 = 0`). For `s = some j` it is the
posterior probability that SNP j is the eQTN (Veyrieras et al. 2008, Methods, "Posterior
Probabilities", Eq. (12)). -/
noncomputable def statePosterior {n J L M : ℕ} (τ : ℝ≥0) (μ p0 : ℝ)
    (Λ : Fin L → ℝ) (δ : Fin J → Fin L → Bool)
    (g : Fin J → Fin n → Fin 3) (A : Fin J → EffectPrior M)
    (y : EuclideanSpace ℝ (Fin n)) (s : Option (Fin J)) : ℝ :=
  stateWeight p0 Λ δ s * stateLikelihood τ μ g A y s /
    geneLikelihood τ μ p0 Λ δ g A y

private theorem expressionMean_eq {n : ℕ} (μ : ℝ) (g : Fin n → Fin 3)
    (b : EuclideanSpace ℝ (Fin 2)) :
    expressionMean μ g b = toLp 2 (fun _ => μ) + toEuclideanLin (design g) b := by
  ext i
  simp [expressionMean, toEuclideanLin, design, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem samplingMarginal {n : ℕ} (τ : ℝ≥0) (μ : ℝ)
    (g : Fin n → Fin 3) (m : EuclideanSpace ℝ (Fin 2))
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.PosSemidef) :
    ((multivariateGaussian m S).prod
      (multivariateGaussian (toLp 2 (fun _ => μ))
        ((τ⁻¹ : ℝ≥0) • (1 : Matrix (Fin n) (Fin n) ℝ)))).map
      (fun z => toEuclideanLin (design g) z.1 + z.2) =
    multivariateGaussian (toLp 2 (fun _ => μ) + toEuclideanLin (design g) m)
      (design g * S * (design g)ᵀ +
        (τ⁻¹ : ℝ≥0) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hQ : ((τ⁻¹ : ℝ≥0) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    exact Matrix.PosSemidef.one.smul (by positivity)
  simpa only [add_comm (toEuclideanLin (design g) m)] using
    map_linear_add_of_indepFun (m := m) (c := toLp 2 (fun _ : Fin n => μ))
      (P := (multivariateGaussian m S).prod
        (multivariateGaussian (toLp 2 (fun _ : Fin n => μ))
          ((τ⁻¹ : ℝ≥0) • (1 : Matrix (Fin n) (Fin n) ℝ))))
      measurable_fst measurable_snd
      (indepFun_prod measurable_id measurable_id) hS hQ
      (by simp [Measure.map_fst_prod]) (by simp [Measure.map_snd_prod]) (design g)

private theorem nullLikelihood_pos {n : ℕ} {τ : ℝ≥0} (hτ : τ ≠ 0) (μ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : 0 < nullLikelihood τ μ y := by
  exact Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ (inv_ne_zero hτ)

private theorem samplingLikelihood_pos {n : ℕ} {τ : ℝ≥0} (hτ : τ ≠ 0) (μ : ℝ)
    (g : Fin n → Fin 3) (b : EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin n)) : 0 < samplingLikelihood τ μ g b y := by
  exact Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ (inv_ne_zero hτ)

private theorem samplingLikelihood_bound {n : ℕ} (τ : ℝ≥0) (μ : ℝ)
    (g : Fin n → Fin 3) (b : EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖samplingLikelihood τ μ g b y‖ ≤ ((Real.sqrt (2 * Real.pi * (τ⁻¹ : ℝ≥0)))⁻¹) ^ n := by
  unfold samplingLikelihood
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _)]
  calc
    (∏ i, gaussianPDFReal (expressionMean μ g b i) τ⁻¹ (y i)) ≤
        ∏ _i : Fin n, (Real.sqrt (2 * Real.pi * (τ⁻¹ : ℝ≥0)))⁻¹ := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact gaussianPDFReal_nonneg _ _ _
      · intro i _
        unfold gaussianPDFReal
        apply mul_le_of_le_one_right (by positivity)
        apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    _ = _ := by simp


private theorem samplingLikelihood_integrable {n : ℕ} (τ : ℝ≥0) (μ : ℝ)
    (g : Fin n → Fin 3) (y : EuclideanSpace ℝ (Fin n))
    (m : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    Integrable (fun b => samplingLikelihood τ μ g b y) (multivariateGaussian m S) := by
  apply Integrable.of_bound (C := ((Real.sqrt (2 * Real.pi * (τ⁻¹ : ℝ≥0)))⁻¹) ^ n)
  · unfold samplingLikelihood expressionMean gaussianPDFReal
    fun_prop
  · exact Filter.Eventually.of_forall fun b => samplingLikelihood_bound τ μ g b y

private theorem samplingIntegral_continuous {n : ℕ} (τ : ℝ≥0) (μ : ℝ)
    (g : Fin n → Fin 3) (m : EuclideanSpace ℝ (Fin 2))
    (S : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (fun y => ∫ b, samplingLikelihood τ μ g b y ∂multivariateGaussian m S) := by
  apply continuous_of_dominated
    (bound := fun _ => ((Real.sqrt (2 * Real.pi * (τ⁻¹ : ℝ≥0)))⁻¹) ^ n)
  · intro y
    exact (samplingLikelihood_integrable τ μ g y m S).aestronglyMeasurable
  · intro y
    exact Filter.Eventually.of_forall fun b => samplingLikelihood_bound τ μ g b y
  · exact integrable_const _
  · apply Filter.Eventually.of_forall
    intro b
    unfold samplingLikelihood gaussianPDFReal
    fun_prop

private theorem alternativeLikelihood_pos {n M : ℕ} {τ : ℝ≥0} (hτ : τ ≠ 0) (μ : ℝ)
    (g : Fin n → Fin 3) (A : EffectPrior M) (y : EuclideanSpace ℝ (Fin n)) :
    0 < alternativeLikelihood τ μ g A y := by
  apply A.weights.evidence_pos
  intro r
  rw [integral_pos_iff_support_of_nonneg
    (fun b => (samplingLikelihood_pos hτ μ g b y).le)
    (samplingLikelihood_integrable τ μ g y (A.mean r) (A.covariance r))]
  have hs : Function.support (fun b => samplingLikelihood τ μ g b y) = Set.univ := by
    ext b
    simp [(samplingLikelihood_pos hτ μ g b y).ne']
  rw [hs]
  simp

private theorem annotationPrior_sum_pos {J L : ℕ} (hJ : 0 < J) (Λ : Fin L → ℝ)
    (δ : Fin J → Fin L → Bool) :
    (∑ j, annotationPrior Λ δ j) = 1 ∧ ∀ j, 0 < annotationPrior Λ δ j := by
  have hs : 0 < ∑ j, Real.exp (annotationScore Λ δ j) := by
    apply Finset.sum_pos'
    · intro j _
      exact (Real.exp_pos _).le
    · exact ⟨⟨0, hJ⟩, Finset.mem_univ _, Real.exp_pos _⟩
  constructor
  · simp only [annotationPrior, ← Finset.sum_div]
    exact div_self hs.ne'
  · intro j
    exact div_pos (Real.exp_pos _) hs

private theorem nullLikelihood_eq_pdf {n : ℕ} {τ : ℝ≥0} (hτ : τ ≠ 0) (μ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    nullLikelihood τ μ y = multivariateGaussianPDFReal (toLp 2 (fun _ => μ))
      ((τ⁻¹ : ℝ≥0) • (1 : Matrix (Fin n) (Fin n) ℝ)) y := by
  classical
  let v : ℝ := (τ⁻¹ : ℝ≥0)
  have hv : 0 < v := by dsimp [v]; positivity
  change nullLikelihood τ μ y = multivariateGaussianPDFReal (toLp 2 (fun _ => μ))
    (v • (1 : Matrix (Fin n) (Fin n) ℝ)) y
  have hdet : (v • (1 : Matrix (Fin n) (Fin n) ℝ)).det = v ^ n := by
    simp
  have hinv : (v • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = v⁻¹ • 1 := by
    apply Matrix.inv_eq_left_inv
    simp [smul_smul, hv.ne']
  have hsqrt : Real.sqrt (v ^ n) = Real.sqrt v ^ n := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hv.le]
  simp only [nullLikelihood, gaussianPDFReal, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
    multivariateGaussianPDFReal, hdet, hinv, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, hsqrt]
  rw [Real.sqrt_mul (by positivity), _root_.mul_inv_rev, mul_pow]
  congr 1
  · simp only [← inv_pow, v]
    ring
  · apply congrArg Real.exp
    simp only [dotProduct, ofLp_sub, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv,
      _root_.mul_inv_rev, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [v]
    ring

private theorem null_sub_design {n : ℕ} (τ : ℝ≥0) (μ : ℝ) (g : Fin n → Fin 3)
    (b : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin n)) :
    nullLikelihood τ μ (y - toEuclideanLin (design g) b) = samplingLikelihood τ μ g b y := by
  unfold nullLikelihood samplingLikelihood
  apply Finset.prod_congr rfl
  intro i _
  rw [expressionMean_eq]
  simp only [PiLp.sub_apply, PiLp.add_apply, gaussianPDFReal]
  congr 2
  ring

private theorem samplingLaw_density {n : ℕ} {τ : ℝ≥0} (hτ : τ ≠ 0) (μ : ℝ)
    (g : Fin n → Fin 3) (m : EuclideanSpace ℝ (Fin 2))
    (S : Matrix (Fin 2) (Fin 2) ℝ) :
    ((multivariateGaussian m S).prod
      (multivariateGaussian (toLp 2 (fun _ => μ))
        ((τ⁻¹ : ℝ≥0) • (1 : Matrix (Fin n) (Fin n) ℝ)))).map
      (fun z => toEuclideanLin (design g) z.1 + z.2) =
    volume.withDensity (fun y => ENNReal.ofReal
      (∫ b, samplingLikelihood τ μ g b y ∂multivariateGaussian m S)) := by
  classical
  have hQ : ((τ⁻¹ : ℝ≥0) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
    exact Matrix.PosDef.one.smul (by positivity)
  have hnoise := multivariateGaussian_eq_withDensity (toLp 2 (fun _ : Fin n => μ)) hQ
  simp_rw [← nullLikelihood_eq_pdf hτ μ] at hnoise
  have hn : Measurable (fun y : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (nullLikelihood τ μ y)) := by
    unfold nullLikelihood gaussianPDFReal
    fun_prop
  have hi : Measurable (fun y => ENNReal.ofReal
      (∫ b, samplingLikelihood τ μ g b y ∂multivariateGaussian m S)) :=
    ENNReal.measurable_ofReal.comp (samplingIntegral_continuous τ μ g m S).measurable
  have hs (y : EuclideanSpace ℝ (Fin n)) :
      Measurable (fun b => ENNReal.ofReal (samplingLikelihood τ μ g b y)) := by
    unfold samplingLikelihood expressionMean gaussianPDFReal
    fun_prop
  rw [hnoise]
  apply Measure.ext_of_lintegral
  intro φ hφ
  rw [lintegral_map hφ (by fun_prop), lintegral_prod _ (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ hi hφ]
  simp only [Pi.mul_apply]
  simp_rw [ofReal_integral_eq_lintegral_ofReal
    (samplingLikelihood_integrable τ μ g _ m S)
    (Filter.Eventually.of_forall fun b => (samplingLikelihood_pos hτ μ g b _).le)]
  simp_rw [← lintegral_mul_const _ (hs _)]
  conv_rhs => rw [lintegral_lintegral_swap (by
    unfold samplingLikelihood expressionMean gaussianPDFReal
    fun_prop)]
  apply lintegral_congr
  intro b
  rw [lintegral_withDensity_eq_lintegral_mul _ hn
    (show Measurable (fun y => φ (toEuclideanLin (design g) b + y)) from by fun_prop)]
  conv_rhs => rw [← lintegral_add_left_eq_self _ (toEuclideanLin (design g) b)]
  apply lintegral_congr
  intro y
  rw [← null_sub_design, add_sub_cancel_left]
  rfl

private theorem samplingIntegral_eq {n : ℕ} {τ : ℝ≥0} (hτ : τ ≠ 0) (μ : ℝ)
    (g : Fin n → Fin 3) (m : EuclideanSpace ℝ (Fin 2))
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.PosSemidef)
    (y : EuclideanSpace ℝ (Fin n)) :
    (∫ b, samplingLikelihood τ μ g b y ∂multivariateGaussian m S) =
      multivariateGaussianPDFReal (toLp 2 (fun _ => μ) + toEuclideanLin (design g) m)
        (design g * S * (design g)ᵀ +
          (τ⁻¹ : ℝ≥0) • (1 : Matrix (Fin n) (Fin n) ℝ)) y := by
  classical
  let C := design g * S * (design g)ᵀ + (τ⁻¹ : ℝ≥0) • (1 : Matrix (Fin n) (Fin n) ℝ)
  let a := toLp 2 (fun _ => μ) + toEuclideanLin (design g) m
  have hQ : ((τ⁻¹ : ℝ≥0) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
    exact Matrix.PosDef.one.smul (by positivity)
  have hHS : (design g * S * (design g)ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same (design g)
  have hC : C.PosDef := Matrix.PosDef.posSemidef_add hHS hQ
  have hcont : Continuous (multivariateGaussianPDFReal a C) := by
    unfold multivariateGaussianPDFReal dotProduct Matrix.mulVec
    fun_prop
  have hnonneg : ∀ y, 0 ≤ multivariateGaussianPDFReal a C y := by
    intro y
    unfold multivariateGaussianPDFReal
    positivity
  have hden : volume.withDensity (fun y => ENNReal.ofReal
        (∫ b, samplingLikelihood τ μ g b y ∂multivariateGaussian m S)) =
      volume.withDensity (fun y => ENNReal.ofReal (multivariateGaussianPDFReal a C y)) :=
    (samplingLaw_density hτ μ g m S).symm.trans
      ((samplingMarginal τ μ g m S hS).trans (multivariateGaussian_eq_withDensity a hC))
  have hae := (withDensity_eq_iff_of_sigmaFinite
    (ENNReal.measurable_ofReal.comp (samplingIntegral_continuous τ μ g m S).measurable).aemeasurable
    (ENNReal.measurable_ofReal.comp hcont.measurable).aemeasurable).mp hden
  have hreal : (fun y => ∫ b, samplingLikelihood τ μ g b y ∂multivariateGaussian m S) =ᵐ[volume]
      multivariateGaussianPDFReal a C := by
    filter_upwards [hae] with y hy
    simpa only [Function.comp_apply, ENNReal.toReal_ofReal (integral_nonneg
      (fun b => (samplingLikelihood_pos hτ μ g b y).le)), ENNReal.toReal_ofReal (hnonneg y)]
      using congrArg ENNReal.toReal hy
  exact congrFun (Measure.eq_of_ae_eq hreal (samplingIntegral_continuous τ μ g m S) hcont) y

private theorem statePrior {J L : ℕ} (hJ : 0 < J) (p0 : ℝ) (hp0 : 0 ≤ p0 ∧ p0 ≤ 1)
    (Λ : Fin L → ℝ) (δ : Fin J → Fin L → Bool) :
    ∃ w : PriorWeights (Option (Fin J)), ∀ s, w s = stateWeight p0 Λ δ s := by
  classical
  obtain ⟨hs, hpos⟩ := annotationPrior_sum_pos hJ Λ δ
  refine ⟨⟨stateWeight p0 Λ δ, ?_, ?_⟩, fun _ => rfl⟩
  · intro s
    cases s with
    | none => exact hp0.1
    | some j => exact mul_nonneg (sub_nonneg.mpr hp0.2) (hpos j).le
  · simp only [Fintype.sum_option, stateWeight, ← Finset.mul_sum, hs]
    ring

private theorem geneLikelihood_ratio {n J L M : ℕ} {τ : ℝ≥0} (hτ : τ ≠ 0)
    (μ p0 : ℝ) (Λ : Fin L → ℝ) (δ : Fin J → Fin L → Bool)
    (g : Fin J → Fin n → Fin 3) (A : Fin J → EffectPrior M)
    (y : EuclideanSpace ℝ (Fin n)) :
    geneLikelihood τ μ p0 Λ δ g A y / nullLikelihood τ μ y =
      p0 + (1 - p0) * ∑ j, annotationPrior Λ δ j * bayesFactor τ μ (g j) (A j) y := by
  classical
  have hn := (nullLikelihood_pos hτ μ y).ne'
  simp only [geneLikelihood, Fintype.sum_option, stateWeight, stateLikelihood, add_div,
    mul_div_cancel_right₀ _ hn, Finset.sum_div, mul_div_assoc, bayesFactor,
    ← Finset.mul_sum, mul_assoc]

private theorem statePosterior_formulas {n J L M : ℕ} {τ : ℝ≥0} (hτ : τ ≠ 0)
    (μ p0 : ℝ) (Λ : Fin L → ℝ) (δ : Fin J → Fin L → Bool)
    (g : Fin J → Fin n → Fin 3) (A : Fin J → EffectPrior M)
    (y : EuclideanSpace ℝ (Fin n)) :
    let R := p0 + (1 - p0) * ∑ j, annotationPrior Λ δ j * bayesFactor τ μ (g j) (A j) y
    (∀ j, statePosterior τ μ p0 Λ δ g A y (some j) =
      (1 - p0) * annotationPrior Λ δ j * bayesFactor τ μ (g j) (A j) y / R) ∧
    statePosterior τ μ p0 Λ δ g A y none = p0 / R := by
  classical
  dsimp only
  have hn := (nullLikelihood_pos hτ μ y).ne'
  have hfactor := (div_eq_iff hn).mp (geneLikelihood_ratio hτ μ p0 Λ δ g A y)
  constructor
  · intro j
    simp only [statePosterior, stateWeight, stateLikelihood, hfactor, bayesFactor]
    field_simp
  · simp only [statePosterior, stateWeight, stateLikelihood, hfactor]
    exact mul_div_mul_right _ _ hn


/-- Annotation-informed hierarchical fine-mapping with zero or one cis-eQTN per gene.
Normal-mixture integration of the additive and dominance regression gives analytical Bayes
factors, the gene likelihood ratio and the unconditional SNP posterior. Independent genes
share `Λ`; their log likelihood differs from the displayed fitting objective by the sum of
null log likelihoods. Maximizers coincide, without asserting existence of a maximizer.
For two SNPs of one gene with equal Bayes factors, the one with the larger annotation score has
at least the other's posterior weight, and strictly more when `p0 < 1`; at `p0 = 1` all SNP
posterior weights vanish.

The finite sample, gene, candidate, annotation and mixture index sets and positive residual
precision are the background conditions of the regression model. `Θ` ranges over admissible
parameters, including effect-prior parameters. Null-model parameters `μ` and `τ` are fixed
with respect to `Θ`, as required when omitting their log likelihood terms. Posterior
normalization reuses `pip` on `Option (Fin (J k))`, retaining the null state.

Source: J.-B. Veyrieras et al., "High-resolution mapping of expression-QTLs yields insight into
human gene regulation", PLoS Genetics 4 (2008), e1000214, Methods, "Hierarchical Model", Equations
(2)–(10), and "Posterior Probabilities", Equation (12),
https://doi.org/10.1371/journal.pgen.1000214. -/
public theorem annotationInformedHierarchicalModel
    (Θ : Type*) (K L : ℕ) (n J M : Fin K → ℕ) (hJ : ∀ k, 0 < J k)
    (τ : Fin K → ℝ≥0) (hτ : ∀ k, τ k ≠ 0) (μ : Fin K → ℝ)
    (g : (k : Fin K) → Fin (J k) → Fin (n k) → Fin 3)
    (δ : (k : Fin K) → Fin (J k) → Fin L → Bool)
    (Y : (k : Fin K) → EuclideanSpace ℝ (Fin (n k)))
    (p0 : Θ → ℝ) (hp0 : ∀ θ, 0 ≤ p0 θ ∧ p0 θ ≤ 1)
    (Λ : Θ → Fin L → ℝ)
    (A : Θ → (k : Fin K) → Fin (J k) → EffectPrior (M k)) :
    let BF := fun θ k j => bayesFactor (τ k) (μ k) (g k j) (A θ k j) (Y k)
    let π := fun θ k j => annotationPrior (Λ θ) (δ k) j
    let P := fun θ k => geneLikelihood (τ k) (μ k) (p0 θ) (Λ θ) (δ k) (g k) (A θ k) (Y k)
    let post := fun θ k s =>
      statePosterior (τ k) (μ k) (p0 θ) (Λ θ) (δ k) (g k) (A θ k) (Y k) s
    let R := fun θ k => p0 θ + (1 - p0 θ) * ∑ j, π θ k j * BF θ k j
    let objective := fun θ => ∑ k, Real.log (R θ k)
    let logLikelihood := fun θ => Real.log (∏ k, P θ k)
    (∀ θ k j, alternativeLikelihood (τ k) (μ k) (g k j) (A θ k j) (Y k) =
      ∑ r, (A θ k j).weights r * multivariateGaussianPDFReal
        (toLp 2 (fun _ => μ k) + toEuclideanLin (design (g k j)) ((A θ k j).mean r))
        (design (g k j) * (A θ k j).covariance r * (design (g k j))ᵀ +
          ((τ k)⁻¹ : ℝ≥0) • (1 : Matrix (Fin (n k)) (Fin (n k)) ℝ)) (Y k)) ∧
    (∀ θ k j, 0 < BF θ k j) ∧
    (∀ θ k, (∑ j, π θ k j) = 1 ∧ ∀ j, 0 < π θ k j) ∧
    (∀ θ k, P θ k / nullLikelihood (τ k) (μ k) (Y k) = R θ k) ∧
    (∀ θ, logLikelihood θ = (∑ k, Real.log (nullLikelihood (τ k) (μ k) (Y k))) +
      objective θ) ∧
    (∀ θ, IsMaxOn logLikelihood Set.univ θ ↔ IsMaxOn objective Set.univ θ) ∧
    (∀ θ k, ∃ w : PriorWeights (Option (Fin (J k))),
      (∀ s, w s = stateWeight (p0 θ) (Λ θ) (δ k) s) ∧
      (∀ s, post θ k s = pip w (fun s => s.elim 1 (BF θ k)) s) ∧
      (∀ j, post θ k (some j) = (1 - p0 θ) * π θ k j * BF θ k j / R θ k) ∧
      post θ k none = p0 θ / R θ k) ∧
    (∀ θ k (j j' : Fin (J k)), BF θ k j = BF θ k j' →
      (annotationScore (Λ θ) (δ k) j ≤ annotationScore (Λ θ) (δ k) j' →
        post θ k (some j) ≤ post θ k (some j')) ∧
      (p0 θ < 1 → annotationScore (Λ θ) (δ k) j < annotationScore (Λ θ) (δ k) j' →
        post θ k (some j) < post θ k (some j'))) ∧
    (∀ θ k, p0 θ = 1 → ∀ j, post θ k (some j) = 0)
    := by
  classical
  dsimp only
  let BF := fun θ k j => bayesFactor (τ k) (μ k) (g k j) (A θ k j) (Y k)
  let π := fun θ k j => annotationPrior (Λ θ) (δ k) j
  let P := fun θ k => geneLikelihood (τ k) (μ k) (p0 θ) (Λ θ) (δ k) (g k) (A θ k) (Y k)
  let R := fun θ k => p0 θ + (1 - p0 θ) * ∑ j, π θ k j * BF θ k j
  have hBF : ∀ θ k j, 0 < BF θ k j := by
    intro θ k j
    exact div_pos (alternativeLikelihood_pos (hτ k) (μ k) (g k j) (A θ k j) (Y k))
      (nullLikelihood_pos (hτ k) (μ k) (Y k))
  have hπ : ∀ θ k, (∑ j, π θ k j) = 1 ∧ ∀ j, 0 < π θ k j := by
    intro θ k
    exact annotationPrior_sum_pos (hJ k) (Λ θ) (δ k)
  have hratio : ∀ θ k, P θ k / nullLikelihood (τ k) (μ k) (Y k) = R θ k := by
    intro θ k
    exact geneLikelihood_ratio (hτ k) (μ k) (p0 θ) (Λ θ) (δ k) (g k) (A θ k) (Y k)
  have hR : ∀ θ k, 0 < R θ k := by
    intro θ k
    obtain ⟨w, hw⟩ := statePrior (hJ k) (p0 θ) (hp0 θ) (Λ θ) (δ k)
    have he := w.evidence_pos (BF := fun s => s.elim 1 (BF θ k)) (by
      intro s
      cases s with
      | none => exact zero_lt_one
      | some j => exact hBF θ k j)
    simpa only [Fintype.sum_option, hw, stateWeight, Option.elim_none, Option.elim_some,
      mul_one, mul_assoc, ← Finset.mul_sum] using he
  have hfactor : ∀ θ k, P θ k = R θ k * nullLikelihood (τ k) (μ k) (Y k) := by
    intro θ k
    exact (div_eq_iff (nullLikelihood_pos (hτ k) (μ k) (Y k)).ne').mp (hratio θ k)
  have hP : ∀ θ k, 0 < P θ k := by
    intro θ k
    rw [hfactor]
    exact mul_pos (hR θ k) (nullLikelihood_pos (hτ k) (μ k) (Y k))
  have hform := fun θ k => statePosterior_formulas (hτ k) (μ k) (p0 θ)
    (Λ θ) (δ k) (g k) (A θ k) (Y k)
  have hlog : ∀ θ, Real.log (∏ k, P θ k) =
      (∑ k, Real.log (nullLikelihood (τ k) (μ k) (Y k))) + ∑ k, Real.log (R θ k) := by
    intro θ
    rw [Real.log_prod (fun k _ => (hP θ k).ne')]
    simp_rw [hfactor, Real.log_mul (hR θ _).ne'
      (nullLikelihood_pos (hτ _) (μ _) (Y _)).ne']
    rw [Finset.sum_add_distrib, add_comm]
  refine ⟨?_, hBF, hπ, hratio, hlog, ?_, ?_, ?_, ?_⟩
  · intro θ k j
    unfold alternativeLikelihood
    apply Finset.sum_congr rfl
    intro r _
    rw [samplingIntegral_eq (hτ k) (μ k) (g k j) ((A θ k j).mean r)
      ((A θ k j).covariance r) ((A θ k j).covariance_posSemidef r)]
  · intro θ
    change IsMaxOn (fun θ => Real.log (∏ k, P θ k)) Set.univ θ ↔
      IsMaxOn (fun θ => ∑ k, Real.log (R θ k)) Set.univ θ
    simp only [isMaxOn_univ_iff, hlog, add_le_add_iff_left]
  · intro θ k
    obtain ⟨w, hw⟩ := statePrior (hJ k) (p0 θ) (hp0 θ) (Λ θ) (δ k)
    refine ⟨w, hw, ?_, (hform θ k).1, (hform θ k).2⟩
    intro s
    have he : (∑ s, w s * s.elim 1 (BF θ k)) = R θ k := by
      simp only [Fintype.sum_option, hw, stateWeight, Option.elim_none, Option.elim_some,
        mul_one, mul_assoc, ← Finset.mul_sum]
      rfl
    change _ = w s * s.elim 1 (BF θ k) / ∑ s, w s * s.elim 1 (BF θ k)
    rw [he, hw]
    cases s with
    | none => simpa only [stateWeight, Option.elim_none, mul_one] using (hform θ k).2
    | some j => exact (hform θ k).1 j
  · intro θ k j j' heq
    have hs : 0 < ∑ j, Real.exp (annotationScore (Λ θ) (δ k) j) := by
      apply Finset.sum_pos'
      · intro j _
        exact (Real.exp_pos _).le
      · exact ⟨j, Finset.mem_univ _, Real.exp_pos _⟩
    constructor
    · intro hscore
      have hprior : π θ k j ≤ π θ k j' :=
        (div_le_div_iff_of_pos_right hs).mpr (Real.exp_le_exp.mpr hscore)
      rw [(hform θ k).1 j, (hform θ k).1 j', ← heq]
      exact (div_le_div_iff_of_pos_right (hR θ k)).mpr
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprior (sub_nonneg.mpr (hp0 θ).2)) (hBF θ k j).le)
    · intro hp hscore
      have hprior : π θ k j < π θ k j' :=
        (div_lt_div_iff_of_pos_right hs).mpr (Real.exp_lt_exp.mpr hscore)
      rw [(hform θ k).1 j, (hform θ k).1 j', ← heq]
      exact (div_lt_div_iff_of_pos_right (hR θ k)).mpr
        (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hprior (sub_pos.mpr hp)) (hBF θ k j))
  · intro θ k hp j
    simp [statePosterior, stateWeight, hp]


end WantedExt.Biology.AnnotationInformedFineMappingWanted
