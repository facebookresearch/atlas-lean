/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.InverseGamma
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Posterior prediction of genetically regulated expression

`grex_eq_posteriorMean` identifies the conditional effect law and sampling density,
normalizes the posterior and expresses its mean prediction using inclusion probabilities.
-/
@[expose] public section

namespace WantedExt.Biology.BayesianGReXWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Hyperparameters per SNP class: an inclusion probability in `[0, 1]` and a nonnegative relative
slab variance for each class, where `true` denotes cis and `false` trans. -/
abbrev Hyperparameters := (Bool → unitInterval) × (Bool → ℝ≥0)

/-- The real-valued latent inclusion indicator: `1` when included, `0` otherwise. -/
def inclusion (γ : Bool) : ℝ := if γ then 1 else 0

/-- SNP effects in the latent representation `wᵢ = γᵢ βᵢ`, with `γᵢ ∈ {0, 1}` the inclusion
indicator and `βᵢ` the slab. -/
def effects {p : ℕ} (γ : Fin p → Bool) (β : Fin p → ℝ) (i : Fin p) : ℝ :=
  inclusion (γ i) * β i

/-- The linear expression predictor of sample `j`, `(X w)ⱼ = ∑ᵢ Xⱼᵢ wᵢ`, for genotypes `X` and
effects `w`. -/
def linearPredictor {n p : ℕ} (X : Fin n → Fin p → ℝ) (w : Fin p → ℝ)
    (j : Fin n) : ℝ := ∑ i, X j i * w i

/-- The latent prior given hyperparameters `θ`: independent indicators, SNP `i` included with the
inclusion probability of its class, and independent slabs, slab `i` distributed as
`N(0, σ_c² σε2)` with `σ_c²` the relative slab variance of its class. -/
noncomputable def latentPrior {p : ℕ} (isCis : Fin p → Bool) (σε2 : ℝ≥0)
    (θ : Hyperparameters) : Measure ((Fin p → Bool) × (Fin p → ℝ)) :=
  (Measure.pi fun i => bernoulliMeasure true false (θ.1 (isCis i))).prod
    (Measure.pi fun i => gaussianReal 0 (θ.2 (isCis i) * σε2))

/-- The spike-and-slab law of SNP class `c`: `π_c N(0, σ_c² σε2) + (1 − π_c) δ₀`, where `π_c`
and `σ_c²` are the class's inclusion probability and relative slab variance in `θ`. -/
noncomputable def spikeSlab (θ : Hyperparameters) (c : Bool) (σε2 : ℝ≥0) : Measure ℝ :=
  ENNReal.ofReal (θ.1 c : ℝ) • gaussianReal 0 (θ.2 c * σε2) +
    ENNReal.ofReal (1 - (θ.1 c : ℝ)) • Measure.dirac 0

/-- The BVSR sampling law: the law of `X w + ε` with `ε` iid `N(0, σε2)`. -/
noncomputable def samplingLaw {n p : ℕ} (X : Fin n → Fin p → ℝ) (w : Fin p → ℝ)
    (σε2 : ℝ≥0) : Measure (Fin n → ℝ) :=
  (Measure.pi fun _ : Fin n => gaussianReal 0 σε2).map
    (fun ε j => linearPredictor X w j + ε j)

/-- The Gaussian log-likelihood of the expression `E`: `∑ⱼ log` of the `N((X w)ⱼ, σε2)` density at
`Eⱼ`, with `w = γ β`. -/
noncomputable def logLikelihood {n p : ℕ} (X : Fin n → Fin p → ℝ)
    (E : Fin n → ℝ) (σε2 : ℝ≥0) (γ : Fin p → Bool) (β : Fin p → ℝ) : ℝ :=
  ∑ j, Real.log (gaussianPDFReal (linearPredictor X (effects γ β) j) σε2 (E j))

/-- The posterior: the prior `P` reweighted by the Gaussian likelihood of `E` given genotypes `X`
and normalized. -/
noncomputable def posterior {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    (P : Measure Ω) (X : Fin n → Fin p → ℝ) (E : Fin n → ℝ) (σε2 : ℝ≥0)
    (γ : Ω → Fin p → Bool) (β : Ω → Fin p → ℝ) : Measure Ω :=
  P.tilted (fun ω => logLikelihood X E σε2 (γ ω) (β ω))

/-- The integral against `ν` of the 0/1 inclusion indicator of SNP `i`; when `ν` is the posterior,
this is the posterior inclusion probability of SNP `i`. -/
noncomputable def posteriorInclusionProbability {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (ν : Measure Ω) (γ : Ω → Fin p → Bool) (i : Fin p) : ℝ :=
  ∫ ω, inclusion (γ ω i) ∂ν

/-- Posterior mean of the slab effect conditional on inclusion; zero on a null event. -/
noncomputable def posteriorSlabMean {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (ν : Measure Ω) (γ : Ω → Fin p → Bool) (β : Ω → Fin p → ℝ) (i : Fin p) : ℝ :=
  ∫ ω, β ω i ∂ProbabilityTheory.cond ν {ω | γ ω i = true}

/-- Bayesian GReX of test sample `j`, `∑ᵢ X̃ⱼᵢ PP̂ᵢ ŵᵢ`: the sum over SNPs `i` of the test genotype
`Xtest j i` times the estimated inclusion probability `PPHat i` times the estimated
conditional slab mean `wHat i`. -/
def grex {m p : ℕ} (Xtest : Fin m → Fin p → ℝ) (PPHat : Fin p → unitInterval)
    (wHat : Fin p → ℝ) (j : Fin m) : ℝ := ∑ i, Xtest j i * (PPHat i : ℝ) * wHat i

section Helpers

private lemma measurable_effects {p : ℕ} :
    Measurable (fun z : (Fin p → Bool) × (Fin p → ℝ) => effects z.1 z.2) := by
  have hi : Measurable inclusion := measurable_of_countable _
  unfold effects
  fun_prop

private lemma map_one_effect (θ : Hyperparameters) (c : Bool) (v : ℝ≥0) :
    ((bernoulliMeasure true false (θ.1 c)).prod (gaussianReal 0 (θ.2 c * v))).map
      (fun z => inclusion z.1 * z.2) = spikeSlab θ c v := by
  have hi : Measurable inclusion := measurable_of_countable _
  have hf : Measurable (fun z : Bool × ℝ => inclusion z.1 * z.2) := by fun_prop
  rw [bernoulliMeasure_def, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.dirac_prod, Measure.dirac_prod, Measure.map_add _ _ hf,
    Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable,
    Measure.map_map hf (by fun_prop), Measure.map_map hf (by fun_prop)]
  simp [Function.comp_def, inclusion, Measure.map_const, spikeSlab,
    ENNReal.ofReal_eq_coe_nnreal (θ.1 c).2.1,
    ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr (θ.1 c).2.2), unitInterval.toNNReal]
  rfl

private lemma latent_effects {p : ℕ} (cis : Fin p → Bool) (v : ℝ≥0) (θ : Hyperparameters) :
    (latentPrior cis v θ).map (fun z => effects z.1 z.2) =
      Measure.pi (fun i => spikeSlab θ (cis i) v) := by
  let μ := fun i => bernoulliMeasure true false (θ.1 (cis i))
  let ν := fun i => gaussianReal 0 (θ.2 (cis i) * v)
  have hp := measurePreserving_arrowProdEquivProdArrow Bool ℝ (Fin p) μ ν
  have hi : Measurable inclusion := measurable_of_countable _
  let f := fun (_ : Fin p) (z : Bool × ℝ) => inclusion z.1 * z.2
  have hf (i) : Measurable (f i) := by unfold f; fun_prop
  unfold latentPrior
  rw [← hp.map_eq, Measure.map_map measurable_effects hp.measurable]
  exact (Measure.pi_map_pi (μ := fun i => (μ i).prod (ν i)) (f := f)
    (fun i => (hf i).aemeasurable)).trans
      (congrArg Measure.pi (funext fun i => map_one_effect θ (cis i) v))

private lemma sampling_density {n p : ℕ} (X : Fin n → Fin p → ℝ) (w : Fin p → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    samplingLaw X w v = (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity
      (fun y => ∏ j, gaussianPDF (linearPredictor X w j) v (y j)) := by
  let u := linearPredictor X w
  let d := fun j => gaussianPDFReal (u j) v
  have hd (j) (x) : 0 ≤ d j x := gaussianPDFReal_nonneg _ _ _
  unfold samplingLaw
  rw [Measure.pi_map_pi (f := fun j x => u j + x) (fun _ => by fun_prop)]
  simp_rw [gaussianReal_map_const_add, zero_add]
  apply Measure.pi_eq
  intro s hs
  have hint (j) : Integrable (d j) (volume.restrict (s j)) :=
    (integrable_gaussianPDFReal _ _).restrict
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have he (y : Fin n → ℝ) : (∏ j, gaussianPDF (linearPredictor X w j) v (y j)) =
      ENNReal.ofReal (∏ j, d j (y j)) :=
    (ENNReal.ofReal_prod_of_nonneg (fun j _ => hd j (y j))).symm
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep hint)
    (Filter.Eventually.of_forall fun y => Finset.prod_nonneg fun j _ => hd j (y j)),
    integral_fintype_prod_eq_prod d, ENNReal.ofReal_prod_of_nonneg
      (fun j _ => integral_nonneg (hd j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [gaussianReal_of_var_ne_zero _ hv, withDensity_apply _ (hs j)]
  exact ofReal_integral_eq_lintegral_ofReal (hint j) (Filter.Eventually.of_forall (hd j))

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ} {γ : Ω → Fin p → Bool} {β : Ω → Fin p → ℝ}

private lemma posterior_prob (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin n → Fin p → ℝ) (E : Fin n → ℝ) {v : ℝ≥0} (hv : 0 < v)
    (hγ : Measurable γ) (hβ : Measurable β) :
    IsProbabilityMeasure (posterior P X E v γ β) := by
  apply isProbabilityMeasure_tilted
  let u := fun ω j => linearPredictor X (effects (γ ω) (β ω)) j
  have hu (j) : Measurable (fun ω => u ω j) := by
    have hi : Measurable inclusion := measurable_of_countable _
    unfold u linearPredictor effects
    fun_prop
  let C := (Real.sqrt (2 * Real.pi * v))⁻¹
  refine (integrable_const (μ := P) (∏ _ : Fin n, C)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    apply Measurable.exp
    unfold logLikelihood
    refine Finset.measurable_fun_sum _ fun j _ => Measurable.log ?_
    exact measurable_uncurry_gaussianPDFReal.comp
      ((hu j).prodMk (measurable_const.prodMk measurable_const))
  · filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, logLikelihood, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun j _ => ?_
    rw [Real.exp_log (gaussianPDFReal_pos _ _ _ hv.ne'), gaussianPDFReal]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

omit [MeasurableSpace Ω] in
private lemma effect_indicator (i : Fin p) :
    (fun ω => effects (γ ω) (β ω) i) =
      {ω | γ ω i = true}.indicator (fun ω => β ω i) := by
  funext ω
  cases h : γ ω i <;> simp [effects, inclusion, Set.indicator, h]

private lemma inclusion_set (hγ : Measurable γ) (i : Fin p) :
    MeasurableSet {ω | γ ω i = true} :=
  ((measurable_pi_apply i).comp hγ) (measurableSet_singleton true)

private lemma effect_mean (ν : Measure Ω) [IsProbabilityMeasure ν] (hγ : Measurable γ)
    (β : Ω → Fin p → ℝ) (i : Fin p) :
    0 ≤ posteriorInclusionProbability ν γ i ∧ posteriorInclusionProbability ν γ i ≤ 1 ∧
    (∫ ω, effects (γ ω) (β ω) i ∂ν) =
      posteriorInclusionProbability ν γ i * posteriorSlabMean ν γ β i := by
  let s := {ω | γ ω i = true}
  have hs := inclusion_set hγ i
  have he : (fun ω => inclusion (γ ω i)) = s.indicator 1 := by
    funext ω
    simp [s, inclusion, Set.indicator]
  rw [posteriorInclusionProbability, he, integral_indicator_one hs]
  refine ⟨measureReal_nonneg, measureReal_le_one, ?_⟩
  rw [effect_indicator, integral_indicator hs, posteriorSlabMean]
  have hr : ν s • ProbabilityTheory.cond ν s = ν.restrict s := by
    by_cases h : ν s = 0
    · rw [h, zero_smul, Measure.restrict_eq_zero.mpr h]
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top ν s), one_smul]
  rw [← hr, integral_smul_measure]
  rfl

end Helpers

/-- In the BGW-TWAS Bayesian variable-selection expression model, SNPs on the target gene's
chromosome within one million base pairs are cis; all others are trans. Reference genotypes
and the observed, covariate-adjusted expression are centered. The sampling model is
`E = Xcis wcis + Xtrans wtrans + ε` with iid `N(0, σε2)` residuals. Conditional on the shared
hyperparameters, independent latent indicators and Gaussian slabs induce independent
spike-and-slab effects, with separate cis/trans inclusion probabilities and slab variances.
The inclusion hyperpriors are `Beta(a c, b c)` and the variance hyperpriors are
`IG(k c, s c)`, where `true` is cis and `false` is trans. The parameters of these proper
hyperpriors and the residual variance are positive.

For the likelihood-defined posterior given `E, X`, the posterior mean of each effect is its
posterior inclusion probability times its conditional slab mean. Consequently, GReX with
exact posterior weights is the posterior mean of the test-cohort linear predictor, averaging
over eQTL inclusion uncertainty. Estimated weights define GReX by the same finite sum; the
posterior-mean identification is asserted when those estimates equal the exact quantities.
The finite first moments required for the stated posterior means are explicit; no moment
condition is imposed on slabs when excluded, or on the prior. Centering is a condition on
observed inputs, not a restriction on every outcome of the Gaussian sampling law. TWAS uses
this imputed expression in an association test with the phenotype.

Source (the model and the GReX sum: Material and Methods, Equations 1–5; the posterior-mean
identification above is not stated there): J. M. Luningham, J. Chen, S. Tang, et al.,
"Bayesian Genome-wide TWAS Method to Leverage both cis- and trans-eQTL Information through
Summary Statistics", American Journal of Human Genetics 107 (2020), 714–726,
https://doi.org/10.1016/j.ajhg.2020.08.022. -/
public theorem grex_eq_posteriorMean
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n p m : ℕ) (X : Fin n → Fin p → ℝ) (E : Fin n → ℝ)
    (Xtest : Fin m → Fin p → ℝ) (isCis : Fin p → Bool)
    (chromosome : Fin p → ℕ) (geneChromosome : ℕ) (distanceToGene : Fin p → ℕ)
    (hPartition : ∀ i, isCis i = true ↔
      chromosome i = geneChromosome ∧ distanceToGene i ≤ 1000000)
    (hCenteredX : ∀ i, ∑ j, X j i = 0) (hCenteredE : ∑ j, E j = 0)
    (σε2 : ℝ≥0) (hNoise : 0 < σε2)
    (a b k s : Bool → ℝ) (hHyper : ∀ c, 0 < a c ∧ 0 < b c ∧ 0 < k c ∧ 0 < s c)
    (H : Ω → Hyperparameters) (γ : Ω → Fin p → Bool) (β : Ω → Fin p → ℝ)
    (hH : Measurable H) (hγ : Measurable γ) (hβ : Measurable β)
    (hBeta : ∀ c, P.map (fun ω => (H ω).1 c : Ω → ℝ) = betaMeasure (a c) (b c))
    (hIG : ∀ c, P.map (fun ω => (H ω).2 c : Ω → ℝ) = invGammaMeasure (k c) (s c))
    (hLatent : ∀ᵐ θ ∂P.map H,
      condDistrib (fun ω => (γ ω, β ω)) H P θ = latentPrior isCis σε2 θ)
    (hMean : ∀ i, Integrable (fun ω => β ω i)
      ((posterior P X E σε2 γ β).restrict {ω | γ ω i = true}))
    (PPHat : Fin p → unitInterval) (wHat : Fin p → ℝ) :
    (∀ᵐ θ ∂P.map H,
      condDistrib (fun ω => effects (γ ω) (β ω)) H P θ =
        Measure.pi (fun i => spikeSlab θ (isCis i) σε2)) ∧
    (∀ w : Fin p → ℝ, samplingLaw X w σε2 =
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity
        (fun y => ∏ j, gaussianPDF (linearPredictor X w j) σε2 (y j))) ∧
    IsProbabilityMeasure (posterior P X E σε2 γ β) ∧
    (∀ i, 0 ≤ posteriorInclusionProbability (posterior P X E σε2 γ β) γ i ∧
      posteriorInclusionProbability (posterior P X E σε2 γ β) γ i ≤ 1 ∧
      (∫ ω, effects (γ ω) (β ω) i ∂posterior P X E σε2 γ β) =
        posteriorInclusionProbability (posterior P X E σε2 γ β) γ i *
          posteriorSlabMean (posterior P X E σε2 γ β) γ β i) ∧
    ((∀ i, (PPHat i : ℝ) = posteriorInclusionProbability (posterior P X E σε2 γ β) γ i ∧
      wHat i = posteriorSlabMean (posterior P X E σε2 γ β) γ β i) →
      ∀ j, grex Xtest PPHat wHat j =
        ∫ ω, linearPredictor Xtest (effects (γ ω) (β ω)) j ∂posterior P X E σε2 γ β)
    := by
  -- The prior marginals, genomic partition and centering specify the model only.
  have _design := And.intro hPartition (And.intro hCenteredX hCenteredE)
  have _hyperpriors := And.intro hHyper (And.intro hBeta hIG)
  let ν := posterior P X E σε2 γ β
  have : IsProbabilityMeasure ν := posterior_prob P X E hNoise hγ hβ
  have hm := effect_mean ν hγ β
  refine ⟨?_, fun w => sampling_density X w hNoise.ne', ‹IsProbabilityMeasure ν›, hm, ?_⟩
  · have hc := condDistrib_comp (μ := P) hH.aemeasurable
      (hγ.prodMk hβ).aemeasurable measurable_effects
    filter_upwards [hc, hLatent] with θ hθ hprior
    exact hθ.trans (by rw [Kernel.map_apply _ measurable_effects, hprior, latent_effects])
  · intro hex j
    have hi (i) : Integrable (fun ω => effects (γ ω) (β ω) i) ν := by
      rw [effect_indicator, integrable_indicator_iff (inclusion_set hγ i)]
      exact hMean i
    unfold grex linearPredictor
    rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (Xtest j i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, (hm i).2.2, (hex i).1, (hex i).2, mul_assoc]

end WantedExt.Biology.BayesianGReXWanted
