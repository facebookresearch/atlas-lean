/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.FineMapping
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.CondDistrib

import MathlibExt.MeasureTheory.Measure.PiWithDensity
import Mathlib.Probability.Kernel.Posterior
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Trans-ethnic fine-mapping

Population Gaussian means and evidence for a shared causal configuration, together with the
fine-mapping model with a logistic annotation prior and population-specific effects.

Source: G. Kichaev and B. Pasaniuc, "Leveraging Functional-Annotation Data in Trans-ethnic
Fine-Mapping Studies", American Journal of Human Genetics 97 (2015), 260–271, Material and
Methods, Equations 1–11, https://doi.org/10.1016/j.ajhg.2015.06.007.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Biology.StatisticalGenetics.FineMapping

open MeasureTheory ProbabilityTheory Matrix WithLp MetaMathlibExt
open scoped NNReal ENNReal

/-- The population-specific Gaussian mean for a shared binary causal configuration: for an LD
matrix `S`, a vector `ncp` of non-centrality parameters and a causal configuration `c` on `M`
SNPs, the vector `S (ncp ∘ 1_c)`, whose `j`-th entry is `∑ k, S j k * ncp k * [c k]`
(Kichaev and Pasaniuc 2015, Equation 3). -/
noncomputable def transEthnicMean (M : ℕ) (S : Matrix (Fin M) (Fin M) ℝ)
    (ncp : Fin M → ℝ) (c : Fin M → Bool) : EuclideanSpace ℝ (Fin M) :=
  toLp 2 (S *ᵥ fun j => ncp j * if c j then 1 else 0)

/-- Conditional evidence from independent populations at one locus: for LD matrices `S p`,
non-centrality vectors `ncp p` and observed Z-score vectors `z p` of the populations `p < P`, and
one causal configuration `c` shared by all populations, the product over `p` of the multivariate
normal density formula `multivariateGaussianPDFReal` with mean `transEthnicMean M (S p) (ncp p) c`
and covariance `S p`, evaluated at `z p` (a density when `S p` is positive definite)
(Kichaev and Pasaniuc 2015, Equations 4 and 6). -/
noncomputable def transEthnicEvidence (M P : ℕ)
    (S : Fin P → Matrix (Fin M) (Fin M) ℝ) (ncp : Fin P → Fin M → ℝ)
    (z : Fin P → EuclideanSpace ℝ (Fin M)) (c : Fin M → Bool) : ℝ :=
  ∏ p, multivariateGaussianPDFReal (transEthnicMean M (S p) (ncp p) c) (S p) (z p)

private noncomputable def annotationLaw (m : ℕ) (t : Fin m → ℝ) :
    Measure (Fin m → Bool) :=
  Measure.pi fun j => bernoulliMeasure true false (unitInterval.sigmoid (t j))

private instance annotationLaw_isProbability (m : ℕ) (t : Fin m → ℝ) :
    IsProbabilityMeasure (annotationLaw m t) := by
  unfold annotationLaw
  infer_instance

private theorem annotationLaw_real_singleton (m : ℕ) (t : Fin m → ℝ) (c : Fin m → Bool) :
    (annotationLaw m t).real {c} =
      ∏ j, Real.sigmoid (t j) ^ (c j).toNat *
        (1 - Real.sigmoid (t j)) ^ (1 - (c j).toNat) := by
  rw [Measure.real, annotationLaw, Measure.pi_singleton, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  cases h : c j <;>
    simp [unitInterval.sigmoid]

private noncomputable def annotationPrior (m : ℕ) (t : Fin m → ℝ) :
    PriorWeights (Fin m → Bool) where
  weight c := (annotationLaw m t).real {c}
  weight_nonneg _ := ENNReal.toReal_nonneg
  sum_weight := by
    classical
    simp only [Measure.real]
    rw [← ENNReal.toReal_sum (fun c _ => measure_ne_top _ _),
      sum_measure_singleton, Finset.coe_univ, measure_univ, ENNReal.toReal_one]

private theorem annotationPrior_pos (m : ℕ) (t : Fin m → ℝ) (c : Fin m → Bool) :
    0 < annotationPrior m t c := by
  change 0 < (annotationLaw m t).real {c}
  rw [annotationLaw_real_singleton]
  apply Finset.prod_pos
  intro j _
  cases c j <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.sub_self,
    Nat.sub_zero, pow_zero, pow_one, one_mul, mul_one]
  · exact sub_pos.mpr (Real.sigmoid_lt_one _)
  · exact Real.sigmoid_pos _

private noncomputable def mixtureJoint (m p : ℕ) (w : PriorWeights (Fin m → Bool))
    (S : Fin p → Matrix (Fin m) (Fin m) ℝ) (ncp : Fin p → Fin m → ℝ) :
    ProbabilityMeasure ((Fin m → Bool) × (Fin p → EuclideanSpace ℝ (Fin m))) :=
  ⟨∑ c, ENNReal.ofReal (w c) • (Measure.dirac c).prod
    (Measure.pi fun k => multivariateGaussian (transEthnicMean m (S k) (ncp k) c) (S k)),
    ⟨by
      change (∑ c, ENNReal.ofReal (w c) • (Measure.dirac c).prod
        (Measure.pi fun k => multivariateGaussian (transEthnicMean m (S k) (ncp k) c) (S k)))
          Set.univ = 1
      simp only [sum_apply, smul_apply,
        measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => w.weight_nonneg c), w.sum_weight]
      exact ENNReal.ofReal_one⟩⟩

private theorem mixtureJoint_fst (m p : ℕ) (t : Fin m → ℝ)
    (S : Fin p → Matrix (Fin m) (Fin m) ℝ) (ncp : Fin p → Fin m → ℝ) :
    (mixtureJoint m p (annotationPrior m t) S ncp).toMeasure.map Prod.fst =
      annotationLaw m t := by
  classical
  change (∑ c, ENNReal.ofReal (annotationPrior m t c) • (Measure.dirac c).prod
    (Measure.pi fun k => multivariateGaussian (transEthnicMean m (S k) (ncp k) c) (S k))).map
      Prod.fst = _
  rw [Measure.map_finset_sum' measurable_fst.aemeasurable]
  simp only [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod,
    measure_univ, one_smul]
  apply Measure.ext_of_singleton
  intro c
  simp [sum_apply, smul_apply, annotationPrior, Measure.real, Pi.single_apply,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem mixtureJoint_rect (m p : ℕ) (w : PriorWeights (Fin m → Bool))
    (S : Fin p → Matrix (Fin m) (Fin m) ℝ) (ncp : Fin p → Fin m → ℝ)
    (c : Fin m → Bool) (s : Set (Fin p → EuclideanSpace ℝ (Fin m))) :
    (mixtureJoint m p w S ncp).toMeasure ({c} ×ˢ s) =
      ENNReal.ofReal (w c) * (Measure.pi fun k =>
        multivariateGaussian (transEthnicMean m (S k) (ncp k) c) (S k)) s := by
  classical
  change (∑ a, ENNReal.ofReal (w a) • (Measure.dirac a).prod
    (Measure.pi fun k => multivariateGaussian (transEthnicMean m (S k) (ncp k) a) (S k)))
      ({c} ×ˢ s) = _
  simp [sum_apply, smul_apply, Measure.prod_prod, Measure.dirac_apply',
    Pi.single_apply]

private theorem mixtureJoint_cond (m p : ℕ) (t : Fin m → ℝ)
    (S : Fin p → Matrix (Fin m) (Fin m) ℝ) (ncp : Fin p → Fin m → ℝ)
    (c : Fin m → Bool) (k : Fin p) :
    condDistrib (fun x => x.2 k) Prod.fst
      (mixtureJoint m p (annotationPrior m t) S ncp).toMeasure c =
        multivariateGaussian (transEthnicMean m (S k) (ncp k) c) (S k) := by
  classical
  let μ := (mixtureJoint m p (annotationPrior m t) S ncp).toMeasure
  have hmass : μ.map Prod.fst {c} = ENNReal.ofReal (annotationPrior m t c) := by
    rw [mixtureJoint_fst]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hpos : ENNReal.ofReal (annotationPrior m t c) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (annotationPrior_pos m t c))
  ext s hs
  rw [condDistrib_apply_of_ne_zero measurable_fst (by fun_prop) c
    (hmass.trans_ne hpos), hmass,
    Measure.map_apply (by fun_prop) ((measurableSet_singleton c).prod hs)]
  have heq : (fun x : (Fin m → Bool) × (Fin p → EuclideanSpace ℝ (Fin m)) =>
      (x.1, x.2 k)) ⁻¹' ({c} ×ˢ s) = {c} ×ˢ (Function.eval k ⁻¹' s) := by
    ext x
    rfl
  rw [heq, mixtureJoint_rect, ← mul_assoc,
    ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, one_mul]
  rw [← (measurePreserving_eval (fun j =>
    multivariateGaussian (transEthnicMean m (S j) (ncp j) c) (S j)) k).map_eq,
    Measure.map_apply (measurable_pi_apply k) hs]

private theorem evidence_pos (m p : ℕ) (S : Fin p → Matrix (Fin m) (Fin m) ℝ)
    (hS : ∀ k, (S k).PosDef) (ncp : Fin p → Fin m → ℝ)
    (z : Fin p → EuclideanSpace ℝ (Fin m)) (c : Fin m → Bool) :
    0 < transEthnicEvidence m p S ncp z c := by
  unfold transEthnicEvidence
  apply Finset.prod_pos
  intro k _
  have hd := (hS k).det_pos
  unfold multivariateGaussianPDFReal
  positivity

private theorem evidence_measurable (m p : ℕ)
    (S : Fin p → Matrix (Fin m) (Fin m) ℝ) (ncp : Fin p → Fin m → ℝ)
    (c : Fin m → Bool) : Measurable (fun z => transEthnicEvidence m p S ncp z c) := by
  unfold transEthnicEvidence multivariateGaussianPDFReal
  fun_prop

/-- A finite product of measures `ν i`, where each `ν i` has the measurable nonnegative
real density `f i` with respect to a σ-finite measure `μ i`, has the density
`y ↦ ∏ i, f i (y i)` with respect to `Measure.pi μ`. -/
private theorem pi_eq_withDensity_ofReal_prod {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ ν : ∀ i, Measure (X i)} [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, X i → ℝ} (hf : ∀ i, Measurable (f i))
    (hf0 : ∀ i x, 0 ≤ f i x) (h : ∀ i, ν i = (μ i).withDensity fun x => ENNReal.ofReal (f i x)) :
    Measure.pi ν = (Measure.pi μ).withDensity fun y => ENNReal.ofReal (∏ i, f i (y i)) := by
  have (i : ι) : SigmaFinite ((μ i).withDensity fun x => ENNReal.ofReal (f i x)) :=
    SigmaFinite.withDensity_ofReal (μ := μ i) (f i)
  rw [funext h, Measure.pi_withDensity fun i => (hf i).ennreal_ofReal]
  congr 1
  funext y
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ => hf0 i (y i)).symm

private theorem component_density (m p : ℕ)
    (S : Fin p → Matrix (Fin m) (Fin m) ℝ) (hS : ∀ k, (S k).PosDef)
    (ncp : Fin p → Fin m → ℝ) (c : Fin m → Bool) :
    (Measure.pi fun k => multivariateGaussian (transEthnicMean m (S k) (ncp k) c) (S k)) =
      (Measure.pi fun _ : Fin p => (volume : Measure (EuclideanSpace ℝ (Fin m)))).withDensity
        (fun z => ENNReal.ofReal (transEthnicEvidence m p S ncp z c)) := by
  unfold transEthnicEvidence
  exact pi_eq_withDensity_ofReal_prod
    (fun k => by
      unfold multivariateGaussianPDFReal
      fun_prop)
    (fun k x => by
      unfold multivariateGaussianPDFReal
      positivity)
    (fun k => multivariateGaussian_eq_withDensity (transEthnicMean m (S k) (ncp k) c) (hS k))

private theorem mixtureJoint_snd (m p : ℕ) (w : PriorWeights (Fin m → Bool))
    (S : Fin p → Matrix (Fin m) (Fin m) ℝ) (hS : ∀ k, (S k).PosDef)
    (ncp : Fin p → Fin m → ℝ) :
    (mixtureJoint m p w S ncp).toMeasure.map Prod.snd =
      (Measure.pi fun _ : Fin p => (volume : Measure (EuclideanSpace ℝ (Fin m)))).withDensity
        (fun z => ENNReal.ofReal (∑ c, transEthnicEvidence m p S ncp z c * w c)) := by
  classical
  change (∑ c, ENNReal.ofReal (w c) • (Measure.dirac c).prod
    (Measure.pi fun k => multivariateGaussian (transEthnicMean m (S k) (ncp k) c) (S k))).map
      Prod.snd = _
  rw [Measure.map_finset_sum' measurable_snd.aemeasurable]
  simp only [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod,
    measure_univ, one_smul]
  simp_rw [component_density m p S hS ncp]
  ext s hs
  simp only [sum_apply, smul_apply, smul_eq_mul, withDensity_apply _ hs]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun c _ =>
    mul_nonneg (evidence_pos m p S hS ncp _ c).le (w.weight_nonneg c))]
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro c _
    simp_rw [ENNReal.ofReal_mul (evidence_pos m p S hS ncp _ c).le]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
  · intro c _
    exact ((evidence_measurable m p S ncp c).mul_const (w c)).ennreal_ofReal

private noncomputable def populationKernel (m p : ℕ)
    (S : Fin p → Matrix (Fin m) (Fin m) ℝ) (ncp : Fin p → Fin m → ℝ) :
    Kernel (Fin m → Bool) (Fin p → EuclideanSpace ℝ (Fin m)) :=
  ⟨fun c => Measure.pi fun k =>
    multivariateGaussian (transEthnicMean m (S k) (ncp k) c) (S k), measurable_of_countable _⟩

private instance populationKernel_isMarkov (m p : ℕ)
    (S : Fin p → Matrix (Fin m) (Fin m) ℝ) (ncp : Fin p → Fin m → ℝ) :
    IsMarkovKernel (populationKernel m p S ncp) :=
  ⟨fun _ => by change IsProbabilityMeasure (Measure.pi _); infer_instance⟩

private theorem mixtureJoint_factor (m p : ℕ) (t : Fin m → ℝ)
    (S : Fin p → Matrix (Fin m) (Fin m) ℝ) (ncp : Fin p → Fin m → ℝ) :
    (mixtureJoint m p (annotationPrior m t) S ncp).toMeasure =
      (annotationLaw m t) ⊗ₘ populationKernel m p S ncp := by
  classical
  ext s hs
  change (∑ c, ENNReal.ofReal (annotationPrior m t c) • (Measure.dirac c).prod
    (Measure.pi fun k => multivariateGaussian (transEthnicMean m (S k) (ncp k) c) (S k))) s = _
  rw [Measure.compProd_apply hs, lintegral_fintype]
  simp [sum_apply, smul_apply, Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left hs,
    populationKernel, annotationPrior, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]

private theorem mixtureJoint_observation (m p : ℕ) (t : Fin m → ℝ)
    (S : Fin p → Matrix (Fin m) (Fin m) ℝ) (ncp : Fin p → Fin m → ℝ) :
    (mixtureJoint m p (annotationPrior m t) S ncp).toMeasure.map Prod.snd =
      populationKernel m p S ncp ∘ₘ annotationLaw m t := by
  rw [mixtureJoint_factor, ← Measure.snd_compProd]
  rfl

/-- The prior-weighted sum `z ↦ ∑ c, transEthnicEvidence m p S ncp z c * w c` is measurable. -/
private theorem mixtureDensity_measurable (m p : ℕ) (w : PriorWeights (Fin m → Bool))
    (S : Fin p → Matrix (Fin m) (Fin m) ℝ) (ncp : Fin p → Fin m → ℝ) :
    Measurable fun z => ∑ c, transEthnicEvidence m p S ncp z c * w c :=
  Finset.measurable_sum _ fun c _ => (evidence_measurable m p S ncp c).mul_const (w c)

private theorem component_rnDeriv (m p : ℕ) (w : PriorWeights (Fin m → Bool))
    (S : Fin p → Matrix (Fin m) (Fin m) ℝ) (hS : ∀ k, (S k).PosDef)
    (ncp : Fin p → Fin m → ℝ) (c : Fin m → Bool) :
    ∀ᵐ z ∂(mixtureJoint m p w S ncp).toMeasure.map Prod.snd,
      ((populationKernel m p S ncp) c).rnDeriv
          ((mixtureJoint m p w S ncp).toMeasure.map Prod.snd) z =
        ENNReal.ofReal (transEthnicEvidence m p S ncp z c /
          ∑ a, w a * transEthnicEvidence m p S ncp z a) := by
  let ν := Measure.pi fun _ : Fin p => (volume : Measure (EuclideanSpace ℝ (Fin m)))
  let f := fun z => ENNReal.ofReal (∑ a, transEthnicEvidence m p S ncp z a * w a)
  have hf : Measurable f := (mixtureDensity_measurable m p w S ncp).ennreal_ofReal
  have hpos : ∀ z, f z ≠ 0 := by
    intro z
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    simpa only [mul_comm] using w.evidence_pos (evidence_pos m p S hS ncp z)
  have hr := Measure.rnDeriv_withDensity_right ((populationKernel m p S ncp) c) ν
    hf.aemeasurable (ae_of_all _ hpos) (ae_of_all _ (fun _ => ENNReal.ofReal_ne_top))
  have he := Measure.rnDeriv_withDensity ν (evidence_measurable m p S ncp c).ennreal_ofReal
  rw [mixtureJoint_snd m p w S hS ncp]
  apply (withDensity_absolutelyContinuous ν f).ae_eq
  filter_upwards [hr, he] with z hz hez
  change ((populationKernel m p S ncp) c).rnDeriv (ν.withDensity f) z = _
  rw [hz]
  change _ * ((Measure.pi fun k =>
    multivariateGaussian (transEthnicMean m (S k) (ncp k) c) (S k))).rnDeriv ν z = _
  rw [component_density m p S hS ncp, hez]
  rw [ENNReal.ofReal_div_of_pos (w.evidence_pos (evidence_pos m p S hS ncp z))]
  simp only [f, div_eq_mul_inv, mul_comm]

private theorem mixtureJoint_posterior (m p : ℕ) (t : Fin m → ℝ)
    (S : Fin p → Matrix (Fin m) (Fin m) ℝ) (hS : ∀ k, (S k).PosDef)
    (ncp : Fin p → Fin m → ℝ) :
    ∀ᵐ z ∂(mixtureJoint m p (annotationPrior m t) S ncp).toMeasure.map Prod.snd,
      (∀ c, (condDistrib Prod.fst Prod.snd
          (mixtureJoint m p (annotationPrior m t) S ncp).toMeasure z {c}).toReal =
        pip (annotationPrior m t) (transEthnicEvidence m p S ncp z) c) ∧
      (∀ j, (condDistrib Prod.fst Prod.snd
          (mixtureJoint m p (annotationPrior m t) S ncp).toMeasure z {c | c j = true}).toReal =
        ∑ c ∈ Finset.univ.filter (fun c => c j = true),
          pip (annotationPrior m t) (transEthnicEvidence m p S ncp z) c) := by
  classical
  let μ := (mixtureJoint m p (annotationPrior m t) S ncp).toMeasure
  let κ := populationKernel m p S ncp
  have hcond : condDistrib Prod.fst Prod.snd μ =ᵐ[μ.map Prod.snd]
      posterior κ (annotationLaw m t) := by
    apply condDistrib_ae_eq_of_measure_eq_compProd measurable_snd.aemeasurable
      measurable_fst.aemeasurable
    rw [mixtureJoint_observation, compProd_posterior_eq_map_swap, ← mixtureJoint_factor]
    rfl
  have hpost := posterior_eq_withDensity_of_countable κ (annotationLaw m t)
  rw [← mixtureJoint_observation] at hpost
  have hRN : ∀ᵐ z ∂μ.map Prod.snd, ∀ c,
      (κ c).rnDeriv (μ.map Prod.snd) z =
        ENNReal.ofReal (transEthnicEvidence m p S ncp z c /
          ∑ a, annotationPrior m t a * transEthnicEvidence m p S ncp z a) :=
    (ae_all_iff.mpr (fun c => component_rnDeriv m p (annotationPrior m t) S hS ncp c))
  filter_upwards [hcond, hpost, hRN] with z hz hp hr
  have hsingle : ∀ c, (condDistrib Prod.fst Prod.snd μ z {c}).toReal =
      pip (annotationPrior m t) (transEthnicEvidence m p S ncp z) c := by
    intro c
    rw [hz, hp]
    simp only [withDensity_apply _ (measurableSet_singleton c), lintegral_singleton]
    rw [hr c]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg
      (evidence_pos m p S hS ncp z c).le
      ((annotationPrior m t).evidence_pos (evidence_pos m p S hS ncp z)).le)]
    change _ * annotationPrior m t c = _
    unfold pip normalizedWeightedEvidence
    ring
  refine ⟨hsingle, ?_⟩
  intro j
  have hset : {c : Fin m → Bool | c j = true} =
      (Finset.univ.filter (fun c : Fin m → Bool => c j = true) : Set (Fin m → Bool)) := by
    ext c
    simp
  rw [hset, ← sum_measure_singleton,
    ENNReal.toReal_sum (fun c _ => measure_ne_top _ _)]
  exact Finset.sum_congr rfl (fun c _ => hsingle c)

/-- Trans-ethnic fine-mapping with a shared causal configuration and a logistic annotation
prior. For finitely many loci, populations and SNPs, positive-definite covariance matrices `S`
population-specific effects and a positive residual standard deviation, the model admits
normalized configuration priors and joint probability laws with NCPs
`β * sqrt (Var(G) * N) / σe`. Conditional on the shared configuration, populations are independent
Gaussians with mean `Σ (λ ∘ C)` and covariance `Σ`. SNP prior indicators are independent
Bernoulli variables with probabilities `sigmoid (γ · A)`.

The product law of independent loci has the stated mixture likelihood as its Lebesgue density.
Bayes' configuration posterior is the normalized product of population densities and prior
weights, expressed using `pip`; each SNP inclusion probability is its marginal over all
configurations containing that SNP. The normalization is strictly positive. The source does not
state this positivity. Regular conditional probabilities are identified almost everywhere under the
observation law, as required for conditioning on continuously distributed Z-scores. SNP counts may
vary by locus; no restriction on the number of causal SNPs or equality of population effects is
imposed.

Kichaev and Pasaniuc (2015) take unit-diagonal LD correlation matrices (`S l p j j = 1`); the
general statement for arbitrary positive-definite matrices `S` is derived here.

Source: G. Kichaev and B. Pasaniuc, "Leveraging Functional-Annotation Data in Trans-ethnic
Fine-Mapping Studies", American Journal of Human Genetics 97 (2015), 260–271, Material and
Methods, Equations 1–11, https://doi.org/10.1016/j.ajhg.2015.06.007. -/
public theorem transEthnicFineMapping (L P D : ℕ) (M : Fin L → ℕ)
    (S : (l : Fin L) → Fin P → Matrix (Fin (M l)) (Fin (M l)) ℝ)
    (hS : ∀ l p, (S l p).PosDef)
    (β : (l : Fin L) → Fin P → Fin (M l) → ℝ)
    (genotypeVariance : (l : Fin L) → Fin P → Fin (M l) → ℝ≥0)
    (N : Fin P → ℕ) (σe : ℝ) (hσe : 0 < σe)
    (A : (l : Fin L) → Fin (M l) → Fin D → ℝ) (γ : Fin D → ℝ) :
    let ncp : (l : Fin L) → Fin P → Fin (M l) → ℝ :=
      fun l p j => β l p j * Real.sqrt (genotypeVariance l p j * (N p : ℝ)) / σe
    let π : (l : Fin L) → Fin (M l) → ℝ := fun l j => Real.sigmoid (γ ⬝ᵥ A l j)
    ∃ (w : (l : Fin L) → PriorWeights (Fin (M l) → Bool))
      (μ : (l : Fin L) → ProbabilityMeasure
        ((Fin (M l) → Bool) × (Fin P → EuclideanSpace ℝ (Fin (M l))))),
      (∀ l c, w l c =
        ∏ j, (π l j) ^ (c j).toNat * (1 - π l j) ^ (1 - (c j).toNat)) ∧
      (∀ l, (μ l).toMeasure =
        ∑ c, ENNReal.ofReal (w l c) •
          (Measure.dirac c).prod (Measure.pi fun p =>
            multivariateGaussian (transEthnicMean (M l) (S l p) (ncp l p) c) (S l p))) ∧
      (∀ l c p, condDistrib (fun x => x.2 p) Prod.fst (μ l).toMeasure c =
        multivariateGaussian (transEthnicMean (M l) (S l p) (ncp l p) c) (S l p)) ∧
      (∀ l, (μ l).toMeasure.map Prod.fst =
        Measure.pi fun j => bernoulliMeasure true false (unitInterval.sigmoid (γ ⬝ᵥ A l j))) ∧
      (Measure.pi (fun l => (μ l).toMeasure.map Prod.snd) =
        Measure.withDensity (Measure.pi fun l =>
          Measure.pi fun _ : Fin P => (volume : Measure (EuclideanSpace ℝ (Fin (M l)))))
          (fun z => ENNReal.ofReal
            (∏ l, ∑ c, transEthnicEvidence (M l) P (S l) (ncp l) (z l) c * w l c))) ∧
      (∀ l z, 0 < ∑ c, w l c * transEthnicEvidence (M l) P (S l) (ncp l) z c) ∧
      (∀ l, ∀ᵐ z ∂(μ l).toMeasure.map Prod.snd,
        (∀ c, (condDistrib Prod.fst Prod.snd (μ l).toMeasure z {c}).toReal =
          pip (w l) (transEthnicEvidence (M l) P (S l) (ncp l) z) c) ∧
        (∀ j, (condDistrib Prod.fst Prod.snd (μ l).toMeasure z {c | c j = true}).toReal =
          ∑ c ∈ Finset.univ.filter (fun c => c j = true),
            pip (w l) (transEthnicEvidence (M l) P (S l) (ncp l) z) c))
    := by
  classical
  have _ := hσe
  dsimp only
  let t : (l : Fin L) → Fin (M l) → ℝ := fun l j => γ ⬝ᵥ A l j
  let ncp : (l : Fin L) → Fin P → Fin (M l) → ℝ :=
    fun l p j => β l p j * Real.sqrt (genotypeVariance l p j * (N p : ℝ)) / σe
  let w := fun l => annotationPrior (M l) (t l)
  let μ := fun l => mixtureJoint (M l) P (w l) (S l) (ncp l)
  refine ⟨w, μ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l c
    exact annotationLaw_real_singleton (M l) (t l) c
  · intro l
    rfl
  · intro l c p
    exact mixtureJoint_cond (M l) P (t l) (S l) (ncp l) c p
  · intro l
    exact mixtureJoint_fst (M l) P (t l) (S l) (ncp l)
  · exact (pi_eq_withDensity_ofReal_prod
      (fun l => mixtureDensity_measurable (M l) P (w l) (S l) (ncp l))
      (fun l z => Finset.sum_nonneg fun c _ =>
        mul_nonneg (evidence_pos (M l) P (S l) (hS l) (ncp l) z c).le ((w l).weight_nonneg c))
      (fun l => mixtureJoint_snd (M l) P (w l) (S l) (hS l) (ncp l)) :)
  · intro l z
    exact (w l).evidence_pos (evidence_pos (M l) P (S l) (hS l) (ncp l) z)
  · intro l
    exact mixtureJoint_posterior (M l) P (t l) (S l) (hS l) (ncp l)

end MathlibExt.Biology.StatisticalGenetics.FineMapping
