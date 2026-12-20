/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Sampling.RandomImportanceWeight
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-!
# ABC SMC model selection on the joint model–parameter space

A joint particle is `x : Σ m, Θ m`; different models need not have the same parameter
space. We index the previous particles by model, so the parameter mixture never applies a
kernel to a parameter of a different model. All definitions concern one population at a
given nonnegative tolerance; they can be used at each tolerance in a decreasing schedule.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ABCSMC

/-- For a discrepancy from the observed data, a nonnegative tolerance `ε`, and `n + 1`
simulations, the fraction within tolerance counts successes including equality and divides
by `n + 1`. This is also the first-population raw weight for a draw from the joint prior;
with one replicate an accepted particle has weight one.

Sources: T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2.1, MS2.1–2.2,
doi:10.1093/bioinformatics/btp619. -/
def acceptanceFraction {D : Type*} {n : ℕ} (δ : D → ℝ≥0) (ε : ℝ≥0)
    (sim : Fin (n + 1) → D) : ℝ≥0 :=
  (∑ i, if δ (sim i) ≤ ε then 1 else 0) / (n + 1 : ℕ)

/-- For a measurable acceptance set `{d | δ d ≤ ε}` and `n + 1` replicates on one seed
space, each with the same simulator probability law `L`, the expectation of the acceptance
fraction is `L {d | δ d ≤ ε}`. Independence of the replicates is not required.

Sources: Derived here by linearity from the replicate indicator average in T. Toni and
M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2.1, MS2.2, doi:10.1093/bioinformatics/btp619. -/
theorem integral_acceptanceFraction {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    {n : ℕ} (δ : D → ℝ≥0) (ε : ℝ≥0) (hs : MeasurableSet {d | δ d ≤ ε})
    (L : ProbabilityMeasure D) (ν : Measure Ω) (sim : Fin (n + 1) → Ω → D)
    (hlaw : ∀ i, HasLaw (sim i) (L : Measure D) ν) :
    (∫ ω, (acceptanceFraction δ ε (fun i ↦ sim i ω) : ℝ) ∂ν) =
      (L : Measure D).real {d | δ d ≤ ε} := by
  let s : Set D := {d | δ d ≤ ε}
  let hit : D → ℝ := s.indicator 1
  have hi : Integrable hit (L : Measure D) := (integrable_const (1 : ℝ)).indicator hs
  have hrep (ω : Ω) : (acceptanceFraction δ ε (fun i ↦ sim i ω) : ℝ) =
      (∑ i, hit (sim i ω)) / (n + 1 : ℕ) := by
    simp only [acceptanceFraction, NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : δ (sim i ω) ≤ ε <;> simp [hit, s, h]
  have hmean (i : Fin (n + 1)) : (∫ ω, hit (sim i ω) ∂ν) = (L : Measure D).real s :=
    ((hlaw i).integral_comp hi.aestronglyMeasurable).trans (integral_indicator_one hs)
  simp_rw [hrep]
  rw [integral_div, integral_finsetSum Finset.univ (f := fun i ω ↦ hit (sim i ω))
    (fun i _ ↦ (hlaw i).integrable_comp hi)]
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- The unnormalized joint ABC target at `x = (m, θ)` is `P(m) P(θ | m)` times the
probability, under the simulator at `x`, that the discrepancy from the observations is at
most `ε`. Model priors and conditional parameter densities are nonnegative; the simulator
law is a probability measure. A posterior density requires division by finite positive
evidence and a measurable acceptance set.

Sources: T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §§1–2,
doi:10.1093/bioinformatics/btp619. -/
def targetDensity {M D : Type*} {Θ : M → Type*} [MeasurableSpace D]
    (prior : M → ℝ≥0) (paramPrior : (m : M) → Θ m → ℝ≥0) (L : Sigma Θ → ProbabilityMeasure D)
    (δ : D → ℝ≥0) (ε : ℝ≥0) (x : Sigma Θ) : ℝ :=
  ((prior x.1 * paramPrior x.1 x.2 : ℝ≥0) : ℝ) * (L x : Measure D).real {d | δ d ≤ ε}

/-- For finitely many models and finitely many particles of each model, the model marginal
estimate is the sum of the nonnegative raw weights in that model divided by the total over
all particles. It is a probability estimate for positive total and is zero for zero total.

Sources: T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2.1, MS3,
doi:10.1093/bioinformatics/btp619. -/
def modelPosterior {M : Type*} {I : M → Type*} [Fintype M] [∀ m, Fintype (I m)]
    (w : (m : M) → I m → ℝ≥0) (m : M) : ℝ≥0 :=
  (∑ i, w m i) / ∑ k, ∑ i, w k i

/-- In any finite population of particles grouped by model with nonnegative raw weights,
the model marginal is the sum within the model of the individually normalized weights.
For zero total both sides vanish.

Sources: T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2.1, MS3,
doi:10.1093/bioinformatics/btp619. -/
theorem modelPosterior_eq_sum {M : Type*} {I : M → Type*} [Fintype M] [∀ m, Fintype (I m)]
    (w : (m : M) → I m → ℝ≥0) (m : M) :
    modelPosterior w m = ∑ i, w m i / (∑ k, ∑ j, w k j) := Finset.sum_div ..

/-- For finitely many models with finite particle sets and nonnegative raw weights of
nonzero total, the normalized model marginal estimates sum to one.

Sources: Derived here from normalization in T. Toni and M. P. H. Stumpf, *Bioinformatics*
26 (2010), §2.1, MS3, doi:10.1093/bioinformatics/btp619. -/
theorem sum_modelPosterior {M : Type*} {I : M → Type*} [Fintype M] [∀ m, Fintype (I m)]
    (w : (m : M) → I m → ℝ≥0) (h : (∑ m, ∑ i, w m i) ≠ 0) :
    ∑ m, modelPosterior w m = 1 := by
  simp only [modelPosterior, ← Finset.sum_div, div_self h]

/-- With unit weights in a finite rejection sample the marginal estimate for model `m`
is its accepted count divided by the total accepted count. An empty sample gives zero.

Sources: T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2, ABC rejection,
doi:10.1093/bioinformatics/btp619. -/
theorem modelPosterior_unit {M : Type*} (I : M → Type*) [Fintype M] [∀ m, Fintype (I m)]
    (m : M) : modelPosterior (fun k (_ : I k) ↦ 1) m =
      (Fintype.card (I m) : ℝ≥0) / Fintype.card (Sigma I) := by
  simp [modelPosterior, Fintype.card_sigma]

/-- Within model `m`, the empirical conditional posterior mass of a parameter set `A` is
its particles' weight in `A` divided by their total weight. The model's particle set is
finite, its weights nonnegative, and division returns zero if the model has zero mass;
only a positive-weight model has an empirical conditional probability law.

Sources: T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2.1, marginalization
after MS3, doi:10.1093/bioinformatics/btp619. -/
def parameterPosterior {M : Type*} {Θ I : M → Type*} [∀ m, Fintype (I m)]
    (w : (m : M) → I m → ℝ≥0) (θ : (m : M) → I m → Θ m) (m : M) (A : Set (Θ m)) : ℝ≥0 :=
  (∑ i, A.indicator (fun _ ↦ w m i) (θ m i)) / ∑ i, w m i

/-- The finite Bayes-factor estimate in favor of `a` over `b` is the ratio of their
posterior odds to their prior odds: `post(a) prior(b) / (post(b) prior(a))`. The marginal
`post` comes from the finite weighted population. No finite estimate is returned if either
prior or the reference model's estimated posterior is zero.

Sources: Derived from Bayes' rule in T. Toni and M. P. H. Stumpf, *Bioinformatics* 26
(2010), §§1–2 and Fig. 4, doi:10.1093/bioinformatics/btp619. -/
def bayesFactorEstimate {M : Type*} {I : M → Type*} [Fintype M] [∀ m, Fintype (I m)]
    (w : (m : M) → I m → ℝ≥0) (prior : M → ℝ≥0) (a b : M) : Option ℝ≥0 :=
  if prior a = 0 ∨ prior b = 0 ∨ modelPosterior w b = 0 then none
  else some (modelPosterior w a * prior b / (modelPosterior w b * prior a))

/-- For models `m`, parameter spaces `Θ m`, and particle index sets `I m`, the inputs to
one later-population proposal are previous particle weights and parameters together with
the model transition masses and the within-model parameter transition densities. The data
store nonnegative scores; the density interpretation uses normalized transition laws.

Sources: T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2.1, MS2.1–2.2,
doi:10.1093/bioinformatics/btp619. -/
structure Perturbation {M : Type*} (Θ I : M → Type*) where
  /-- Nonnegative previous particle weights, indexed first by model and then by particle.

Sources: Toni and Stumpf, §2.1, MS2.1–2.2, doi:10.1093/bioinformatics/btp619. -/
  weight : (m : M) → I m → ℝ≥0
  /-- Parameter of each previous particle, in the space of its own model.

Sources: Toni and Stumpf, §2.1, MS2.1–2.2, doi:10.1093/bioinformatics/btp619. -/
  parameter : (m : M) → I m → Θ m
  /-- Nonnegative mass assigned to a discrete destination model by a source model. It is
  a transition probability when the row sums to one over destination models.

Sources: Toni and Stumpf, §2.1, MS2.1–2.2, doi:10.1093/bioinformatics/btp619. -/
  modelKernel : M → M → ℝ≥0
  /-- Nonnegative score at a new parameter given its model and old parameter. When this score
  is a measurable density of the specified Markov transition relative to the model's reference
  measure, its integral over a measurable event is that event's transition probability.

Sources: Toni and Stumpf, §2.1, MS2.1–2.2, doi:10.1093/bioinformatics/btp619. -/
  parameterKernel : (m : M) → Θ m → Θ m → ℝ≥0

/-- In a finite weighted population the mass proposed for destination model `m` is
`∑ k, post(k) KM(m | k)`, prior to drawing a within-model ancestor or simulating any data.

Sources: T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2.1, MS2.1,
doi:10.1093/bioinformatics/btp619. -/
def Perturbation.modelMoveMass {M : Type*} {Θ I : M → Type*} [Fintype M] [∀ m, Fintype (I m)]
    (Q : Perturbation Θ I) (m : M) : ℝ≥0 := ∑ k, modelPosterior Q.weight k * Q.modelKernel k m

/-- At `x = (m, θ)` the joint proposal score is the previous model marginal mixed through
`KM`, times the weighted mixture of `KP_m(θ | θ_j)` over previous particles of the
*destination* model, divided by that model's previous weight total. The model and particle
index sets are finite. Empty or zero-weight destination fibers give zero, not a replacement
parameter law. This is the proposal density for normalized kernels, positive total weight
and a model move that lands only in positive-weight fibers.

Sources: T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2.1, MS2.1 and
denominator `S` in MS2.2, doi:10.1093/bioinformatics/btp619. -/
def Perturbation.density {M : Type*} {Θ I : M → Type*} [Fintype M] [∀ m, Fintype (I m)]
    (Q : Perturbation Θ I) (x : Sigma Θ) : ℝ≥0 :=
  Q.modelMoveMass x.1 *
    ((∑ i, Q.weight x.1 i * Q.parameterKernel x.1 (Q.parameter x.1 i) x.2) /
      ∑ i, Q.weight x.1 i)

private theorem measurable_modelInclusion {M : Type*} {Θ : M → Type*}
    [∀ m, MeasurableSpace (Θ m)] (m : M) : Measurable (Sigma.mk (β := Θ) m) :=
  fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mp hs m

/-- Given finite model and particle sets and a parameter transition kernel `K m` on each
model's measurable parameter space, form the raw candidate measure on their disjoint union.
Mix over destination models with their perturbed masses; within each destination mix the
parameter transitions from its own ancestors, weighted by their shares of that model's
previous total. The pushforward tags each new parameter with the destination model.
There is no conditioning on positive prior or successful simulation in this measure.

Sources: T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2.1, MS2.1,
doi:10.1093/bioinformatics/btp619. -/
def Perturbation.proposalMeasure {M : Type*} {Θ I : M → Type*} [Fintype M]
    [∀ m, Fintype (I m)] [∀ m, MeasurableSpace (Θ m)] (Q : Perturbation Θ I)
    (K : (m : M) → Kernel (Θ m) (Θ m)) : Measure (Sigma Θ) :=
  Measure.sum fun m ↦ (Q.modelMoveMass m : ℝ≥0∞) • Measure.sum fun i ↦
    ((Q.weight m i / ∑ j, Q.weight m j : ℝ≥0) : ℝ≥0∞) •
      ((K m) (Q.parameter m i)).map (Sigma.mk m)

/-- Suppose that for each model the parameter transition from every ancestor has the stated
measurable parameter density relative to that model's reference measure `ρ m`. For finite
model and particle sets, the reference measure on the disjoint union (the sum of the tagged
references) weighted by `Q.density` is the composed raw proposal measure. This equality of
measures also covers zero-total fibers; unit mass needs the separate normalization conditions.

Sources: Derived from the two draws and denominator `S` of T. Toni and M. P. H. Stumpf,
*Bioinformatics* 26 (2010), §2.1, MS2.1–2.2, doi:10.1093/bioinformatics/btp619. -/
theorem Perturbation.withDensity_eq_proposalMeasure {M : Type*} {Θ I : M → Type*}
    [Fintype M] [∀ m, Fintype (I m)] [∀ m, MeasurableSpace (Θ m)] (Q : Perturbation Θ I)
    (ρ : (m : M) → Measure (Θ m)) (K : (m : M) → Kernel (Θ m) (Θ m))
    (hm : ∀ m i, Measurable (Q.parameterKernel m (Q.parameter m i)))
    (hk : ∀ m i, (K m) (Q.parameter m i) = (ρ m).withDensity
      fun θ ↦ (Q.parameterKernel m (Q.parameter m i) θ : ℝ≥0∞)) :
    (Measure.sum fun m ↦ (ρ m).map (Sigma.mk m)).withDensity (fun x ↦ (Q.density x : ℝ≥0∞)) =
      Q.proposalMeasure K := by
  let c (m : M) (i : I m) : ℝ≥0 := Q.weight m i / ∑ j, Q.weight m j
  let k (m : M) (i : I m) (θ : Θ m) : ℝ≥0∞ := Q.parameterKernel m (Q.parameter m i) θ
  have hkm (m : M) (i : I m) : Measurable (k m i) :=
    ENNReal.continuous_coe.measurable.comp (hm m i)
  have mix (m : M) (θ : Θ m) : (Q.density ⟨m, θ⟩ : ℝ≥0∞) =
      (Q.modelMoveMass m : ℝ≥0∞) * ∑ i, (c m i : ℝ≥0∞) * k m i θ := by
    simp only [density, k, c, ← ENNReal.coe_mul, ← ENNReal.ofNNReal_finsetSum, Finset.sum_div,
      div_mul_eq_mul_div₀]
  have hg : Measurable (fun x ↦ (Q.density x : ℝ≥0∞)) := by
    intro s hs
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro m
    change MeasurableSet ((fun θ : Θ m ↦ (Q.density ⟨m, θ⟩ : ℝ≥0∞)) ⁻¹' s)
    simp_rw [mix]
    exact (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ ↦
      measurable_const.mul (hkm m i))) hs
  ext A hA
  rw [withDensity_sum]
  simp only [proposalMeasure, Measure.sum_apply _ hA, tsum_fintype, smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [withDensity_apply _ hA, Measure.restrict_map (measurable_modelInclusion m) hA,
    lintegral_map hg (measurable_modelInclusion m)]
  simp_rw [mix]
  rw [lintegral_const_mul' _ _ (by finiteness), lintegral_finsetSum Finset.univ
    (f := fun i θ ↦ (c m i : ℝ≥0∞) * k m i θ) (fun i _ ↦ measurable_const.mul (hkm m i))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_const_mul' _ _ (by finiteness), Measure.map_apply (measurable_modelInclusion m) hA,
    hk, withDensity_apply _ (measurable_modelInclusion m hA)]

/-- The composed raw proposal is a probability law if the previous finite weighted
population has nonzero total, each model transition row sums to one, each parameter
transition is a Markov kernel, and the proposed model mass is zero on zero-weight fibers.
In particular an extinct model needs no arbitrary conditional ancestor distribution.

Sources: Derived from T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2.1,
MS2.1, doi:10.1093/bioinformatics/btp619. -/
theorem Perturbation.isProbabilityMeasure_proposalMeasure {M : Type*} {Θ I : M → Type*}
    [Fintype M] [∀ m, Fintype (I m)] [∀ m, MeasurableSpace (Θ m)] (Q : Perturbation Θ I)
    (K : (m : M) → Kernel (Θ m) (Θ m)) [∀ m, IsMarkovKernel (K m)]
    (hpos : (∑ m, ∑ i, Q.weight m i) ≠ 0) (hrow : ∀ k, ∑ m, Q.modelKernel k m = 1)
    (hlive : ∀ m, (∑ i, Q.weight m i) = 0 → Q.modelMoveMass m = 0) :
    IsProbabilityMeasure (Q.proposalMeasure K) := by
  have hmass : ∑ m, Q.modelMoveMass m = 1 := by
    unfold modelMoveMass
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hrow, mul_one, sum_modelPosterior _ hpos]
  have hcond (m : M) : (Q.modelMoveMass m : ℝ≥0∞) *
      (∑ i, ((Q.weight m i / ∑ j, Q.weight m j : ℝ≥0) : ℝ≥0∞)) = Q.modelMoveMass m := by
    by_cases hz : (∑ i, Q.weight m i) = 0
    · simp [hlive m hz]
    · rw [← ENNReal.ofNNReal_finsetSum, ← Finset.sum_div, div_self hz]
      simp
  constructor
  simp only [proposalMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype,
    smul_apply, smul_eq_mul, Measure.map_apply (measurable_modelInclusion _) .univ,
    Set.preimage_univ, measure_univ, mul_one, hcond]
  rw [← ENNReal.ofNNReal_finsetSum, hmass, ENNReal.coe_one]

/-- The two-stage density integrates to one against the sum of tagged model reference
measures when the finite previous population has nonzero total, model transition masses
sum to one in each row and give no incoming mass to a zero-weight fiber, and the parameter
transitions are Markov kernels with the stated measurable densities at the ancestors.

Sources: Derived from T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2.1,
MS2.1–2.2, doi:10.1093/bioinformatics/btp619. -/
theorem Perturbation.lintegral_density {M : Type*} {Θ I : M → Type*} [Fintype M]
    [∀ m, Fintype (I m)] [∀ m, MeasurableSpace (Θ m)] (Q : Perturbation Θ I)
    (ρ : (m : M) → Measure (Θ m)) (K : (m : M) → Kernel (Θ m) (Θ m))
    [∀ m, IsMarkovKernel (K m)] (hpos : (∑ m, ∑ i, Q.weight m i) ≠ 0)
    (hrow : ∀ k, ∑ m, Q.modelKernel k m = 1)
    (hlive : ∀ m, (∑ i, Q.weight m i) = 0 → Q.modelMoveMass m = 0)
    (hm : ∀ m i, Measurable (Q.parameterKernel m (Q.parameter m i)))
    (hk : ∀ m i, (K m) (Q.parameter m i) = (ρ m).withDensity
      fun θ ↦ (Q.parameterKernel m (Q.parameter m i) θ : ℝ≥0∞)) :
    (∫⁻ x, (Q.density x : ℝ≥0∞) ∂(Measure.sum fun m ↦ (ρ m).map (Sigma.mk m))) = 1 := by
  have := Q.isProbabilityMeasure_proposalMeasure K hpos hrow hlive
  have h := congrArg (fun μ : Measure (Sigma Θ) ↦ μ Set.univ)
    (Q.withDensity_eq_proposalMeasure ρ K hm hk)
  simpa only [withDensity_apply _ .univ, Measure.restrict_univ, measure_univ] using h

/-- For a raw law `R` of the joint candidate and its `n + 1` simulated datasets, let `S` be
the retention event: positive joint prior and at least one simulation within tolerance.
If `S` and a joint-parameter event `A` are measurable, the mass assigned to `A` after
conditioning on retention and forgetting the replicates is `R(S ∩ fst⁻¹ A) / R(S)`.
It is a retained-draw probability for a raw probability law with `R(S) > 0`; a null
retention event gives the zero measure, not a retained draw.

Sources: Derived from the rejection step of T. Toni and M. P. H. Stumpf, *Bioinformatics*
26 (2010), §2.1, MS2.1–2.2, doi:10.1093/bioinformatics/btp619. -/
theorem retainedDraw_apply {M D : Type*} {Θ : M → Type*} [MeasurableSpace (Sigma Θ)]
    [MeasurableSpace D] {n : ℕ} (prior : M → ℝ≥0) (paramPrior : (m : M) → Θ m → ℝ≥0)
    (δ : D → ℝ≥0) (ε : ℝ≥0) (R : Measure (Sigma Θ × (Fin (n + 1) → D)))
    (A : Set (Sigma Θ)) (hA : MeasurableSet A) :
    let S := {z : Sigma Θ × (Fin (n + 1) → D) | prior z.1.1 * paramPrior z.1.1 z.1.2 ≠ 0 ∧
      acceptanceFraction δ ε z.2 ≠ 0}
    MeasurableSet S → ((cond R S).map Prod.fst) A = R (S ∩ Prod.fst ⁻¹' A) / R S := by
  intro S hS
  rw [Measure.map_apply measurable_fst hA, cond_apply hS, ENNReal.div_eq_inv_mul]

/-- The unnormalized later-population weight at `(m, θ)` is the model prior times its
conditional parameter prior density times the acceptance fraction of the `n + 1` replicate
datasets, divided by the two-stage proposal density. The model and particle sets are
finite, densities and weights nonnegative. Zero prior or no successful replicate yields
zero weight. Division at zero proposal is totalized to zero, not an off-support correction.

Sources: T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010), §2.1, MS2.2,
doi:10.1093/bioinformatics/btp619. -/
def Perturbation.weightUpdate {M D : Type*} {Θ I : M → Type*} [Fintype M] [∀ m, Fintype (I m)]
    {n : ℕ} (Q : Perturbation Θ I) (prior : M → ℝ≥0) (paramPrior : (m : M) → Θ m → ℝ≥0)
    (δ : D → ℝ≥0) (ε : ℝ≥0) (x : Sigma Θ) (sim : Fin (n + 1) → D) : ℝ≥0 :=
  prior x.1 * paramPrior x.1 x.2 * acceptanceFraction δ ε sim / Q.density x

/-- For finite model and particle sets and arbitrary model-specific parameter spaces,
let `μ` be a reference measure on their disjoint union. Suppose the joint proposal density
is a.e. measurable and the ABC target vanishes a.e. where the proposal vanishes. At each
joint point each of the `n + 1` replicate simulations has its specified probability law,
and the tolerance event is measurable. The iterated integral of the *raw* update times a
real test function, over simulator seeds and then the proposal, equals the integral of the
test function times the unnormalized ABC target. These are expectations when the proposal
is a probability density and the observables integrable; this is not an unbiasedness claim
for self-normalized weights or for particles conditional on acceptance.

Sources: Derived here from T. Toni and M. P. H. Stumpf, *Bioinformatics* 26 (2010),
§2.1, MS2.1–2.2, doi:10.1093/bioinformatics/btp619. -/
theorem Perturbation.integral_weightUpdate {M D Ω : Type*} {Θ I : M → Type*}
    [Fintype M] [∀ m, Fintype (I m)] [MeasurableSpace (Sigma Θ)] [MeasurableSpace D]
    [MeasurableSpace Ω] {n : ℕ} (Q : Perturbation Θ I) (prior : M → ℝ≥0)
    (paramPrior : (m : M) → Θ m → ℝ≥0) (δ : D → ℝ≥0) (ε : ℝ≥0)
    (hs : MeasurableSet {d | δ d ≤ ε}) (μ : Measure (Sigma Θ)) (ν : Sigma Θ → Measure Ω)
    (L : Sigma Θ → ProbabilityMeasure D) (sim : Sigma Θ → Fin (n + 1) → Ω → D)
    (hlaw : ∀ x i, HasLaw (sim x i) (L x : Measure D) (ν x)) (f : Sigma Θ → ℝ)
    (hq : AEMeasurable Q.density μ)
    (hcover : ∀ᵐ x ∂μ, Q.density x = 0 → targetDensity prior paramPrior L δ ε x = 0) :
    (∫ x, (∫ ω, (Q.weightUpdate prior paramPrior δ ε x (fun i ↦ sim x i ω) : ℝ) * f x ∂ν x)
      ∂(μ.withDensity fun x ↦ (Q.density x : ℝ≥0∞))) =
      ∫ x, targetDensity prior paramPrior L δ ε x * f x ∂μ := by
  let p (x : Sigma Θ) := prior x.1 * paramPrior x.1 x.2
  let b (x : Sigma Θ) (ω : Ω) := (acceptanceFraction δ ε (fun i ↦ sim x i ω) : ℝ)
  have hb (x : Sigma Θ) : (∫ ω, b x ω ∂ν x) = (L x : Measure D).real {d | δ d ≤ ε} :=
    integral_acceptanceFraction δ ε hs (L x) (ν x) (sim x) (hlaw x)
  have hc : ∀ᵐ x ∂μ, Q.density x = 0 → (p x : ℝ) * (∫ ω, b x ω ∂ν x) = 0 := by
    simpa only [hb, p, targetDensity] using hcover
  simpa only [weightUpdate, targetDensity, NNReal.coe_div, NNReal.coe_mul, hb, p, b] using
    integral_randomWeight_div_proposal μ ν p Q.density b f hq hc

end ABCSMC

end
