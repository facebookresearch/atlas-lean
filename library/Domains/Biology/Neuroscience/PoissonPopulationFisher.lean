/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.ParametricNeuralTuning
public import Domains.Biology.Neuroscience.PoissonSpikeCountEncoding
public import MathlibExt.Probability.Statistics.VectorInference
import Domains.Biology.PopulationGenetics.DistributionOfFitnessEffects
import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.Probability.Independence.Integration

/-!
# Fisher information of an independent Poisson neural population

For `N` conditionally independent Poisson neurons with positive `C¹` tuning curves `fᵢ` on an
open stimulus set `Θ ⊆ ℝᴰ` and exposure `T > 0`, the Fisher information of the spike-count law
adds up over neurons: it is `T ∑ᵢ fᵢ'(s)² / fᵢ(s)` for a scalar stimulus and the operator
`T ∑ᵢ ∇fᵢ(s) ∇fᵢ(s)ᵀ / fᵢ(s)` for a vector stimulus.

## Main results

* `independent_poisson_population_fisher_information`: both formulas.

## Implementation notes

The tuning curves enter through `EuclideanPopulationTuningModel`, not through
`parametric_neural_tuning_models`, the declaration linked to the page on parametric neural tuning
curves, which builds the Gaussian and cosine example models and is not used here.

## References

* [H. S. Seung and H. Sompolinsky, "Simple models for reading neuronal population
  codes"][seung1993simple] (not read; unverified)
* [P. Dayan and L. F. Abbott, *Theoretical Neuroscience*
  (Ch. 3, §3.3, Eqs. (3.44)–(3.45))][dayan2001theoretical] (not read; unverified)
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.PoissonPopulationFisher

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace NNReal
open WantedExt.Biology.ParametricNeuralTuningWanted (EuclideanPopulationTuningModel)
open MathlibExt.Probability.Statistics.PoissonLikelihood (poissonLik poissonLik_pos
  poissonLogLik pi_poissonMeasure_real_singleton log_pi_poissonMeasure_real_singleton)

/-- A Poisson count is square integrable, with mean and variance equal to its parameter. -/
private theorem poisson_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {m : ℝ≥0} (hX : HasLaw X (poissonMeasure m) P) :
    MemLp (fun ω => (X ω : ℝ)) 2 P ∧ ∫ ω, (X ω : ℝ) ∂P = m ∧
      ∫ ω, ((X ω : ℝ) - m) ^ 2 ∂P = m := by
  have hmem : MemLp (fun k : ℕ => (k : ℝ)) 2 (poissonMeasure m) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
      (integrable_natCast_sq_poissonMeasure m)
  refine ⟨hX.memLp_comp hmem, ?_, ?_⟩
  · rw [← integral_natCast_poissonMeasure m]
    exact hX.integral_comp (f := fun k : ℕ => (k : ℝ))
      (measurable_of_countable _).aestronglyMeasurable
  · have h2 : ∫ ω, ((X ω : ℝ) - m) ^ 2 ∂P = ∫ k, ((k : ℝ) - m) ^ 2 ∂(poissonMeasure m) :=
      hX.integral_comp (f := fun k : ℕ => ((k : ℝ) - m) ^ 2)
        (measurable_of_countable _).aestronglyMeasurable
    have hv := variance_natCast_poissonMeasure m
    rw [variance_eq_integral (measurable_of_countable _).aemeasurable,
      integral_natCast_poissonMeasure] at hv
    rw [h2, hv]

/-- Centered independent Poisson counts are uncorrelated, and each has variance equal to its
parameter. -/
private theorem poisson_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [DecidableEq ι] {X : ι → Ω → ℕ} {m : ι → ℝ≥0}
    (hX : ∀ i, HasLaw (X i) (poissonMeasure (m i)) P) (hind : iIndepFun X P) (i j : ι) :
    ∫ ω, ((X i ω : ℝ) - m i) * ((X j ω : ℝ) - m j) ∂P = if i = j then (m i : ℝ) else 0 := by
  split_ifs with hij
  · subst hij
    simpa [sq] using (poisson_moments (hX i)).2.2
  · have hcen : ∀ l, ∫ ω, ((X l ω : ℝ) - m l) ∂P = 0 := fun l => by
      rw [integral_sub (((poisson_moments (hX l)).1).integrable one_le_two) (integrable_const _),
        (poisson_moments (hX l)).2.1]
      simp
    have hmeas : ∀ l, AEStronglyMeasurable (fun ω => (X l ω : ℝ) - m l) P := fun l =>
      ((measurable_of_countable fun k : ℕ => (k : ℝ) - m l).comp_aemeasurable
        (hX l).aemeasurable).aestronglyMeasurable
    have hind' : IndepFun (fun ω => (X i ω : ℝ) - m i) (fun ω => (X j ω : ℝ) - m j) P :=
      (hind.indepFun hij).comp (measurable_of_countable fun k : ℕ => (k : ℝ) - m i)
        (measurable_of_countable fun k : ℕ => (k : ℝ) - m j)
    have h := IndepFun.integral_mul_eq_mul_integral hind' (hmeas i) (hmeas j)
    rw [hcen i, hcen j, mul_zero] at h
    exact h

/-- At a stimulus `s ∈ Θ`, the count likelihood is positive and differentiable in the stimulus,
the score is square integrable, and the Fisher information operator is
`T ∑ᵢ fᵢ(s)⁻¹ ∇fᵢ(s) ∇fᵢ(s)ᵀ`. -/
private theorem fisher_at {D N : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin D))} {T : ℝ}
    {f : EuclideanSpace ℝ (Fin D) → Fin N → ℝ}
    (model : EuclideanPopulationTuningModel D N Θ T f)
    {Ω : Type*} [MeasurableSpace Ω] (P : EuclideanSpace ℝ (Fin D) → Measure Ω)
    [∀ s, IsProbabilityMeasure (P s)] (n : EuclideanSpace ℝ (Fin D) → Fin N → Ω → ℕ)
    (hPoisson : ∀ s ∈ Θ, ∀ i, HasLaw (n s i) (poissonMeasure (T * f s i).toNNReal) (P s))
    (hIndep : ∀ s ∈ Θ, iIndepFun (n s) (P s))
    (hlik : ∀ t ∈ Θ, ∀ k : Fin N → ℕ,
      (P t).real {ω | ∀ i, n t i ω = k i} = ∏ i, poissonLik (T * f t i) (k i))
    {s : EuclideanSpace ℝ (Fin D)} (hs : s ∈ Θ) :
    let p : EuclideanSpace ℝ (Fin D) → (Fin N → ℕ) → ℝ :=
      fun t k => (P t).real {ω | ∀ i, n t i ω = k i}
    (∀ k, 0 < p s k) ∧ (∀ k, DifferentiableAt ℝ (fun t => p t k) s) ∧
      MemLp (MathlibExt.Probability.Statistics.VectorInference.score p s) 2
        (MathlibExt.Probability.Statistics.FisherInformation.lawOf Measure.count p s) ∧
      MathlibExt.Probability.Statistics.VectorInference.fisherInformation Measure.count p s =
        T • ∑ i, (f s i)⁻¹ • InnerProductSpace.rankOne ℝ (gradient (fun t => f t i) s)
          (gradient (fun t => f t i) s) := by
  intro p
  classical
  have hT := model.exposure_pos
  have hfs : ∀ i, 0 < f s i := model.positive s hs
  have hlik : ∀ t ∈ Θ, ∀ k : Fin N → ℕ, p t k = ∏ i, poissonLik (T * f t i) (k i) := hlik
  have hnhds : Θ ∈ 𝓝 s := model.domain_open.mem_nhds hs
  have hdiff : ∀ i, DifferentiableAt ℝ (fun t => f t i) s := fun i =>
    ((model.regularity i).differentiableOn one_ne_zero).differentiableAt hnhds
  -- The Poisson log-likelihood and its derivative.
  let ℓ : (Fin N → ℕ) → EuclideanSpace ℝ (Fin D) → ℝ := fun k t =>
    poissonLogLik (fun i => T * f t i) k
  have hlog : ∀ k, ∀ᶠ t in 𝓝 s, p t k = Real.exp (ℓ k t) := by
    intro k
    filter_upwards [hnhds] with t ht
    have hpos : ∀ i, 0 < T * f t i := fun i => mul_pos hT (model.positive t ht i)
    have hl : Real.log (∏ i, poissonLik (T * f t i) (k i)) =
        poissonLogLik (fun i => T * f t i) k := by
      have h := log_pi_poissonMeasure_real_singleton (fun i => (T * f t i).toNNReal)
        (fun i => Real.toNNReal_pos.2 (hpos i)) k
      rw [pi_poissonMeasure_real_singleton (fun i => (T * f t i).toNNReal) k] at h
      simpa [poissonLik, Real.coe_toNNReal _ (hpos _).le] using h
    rw [hlik t ht k]
    exact (Real.exp_log (Finset.prod_pos fun i _ => poissonLik_pos (hpos i) (k i))).symm.trans
      (congrArg Real.exp hl)
  have hℓd : ∀ k, HasFDerivAt (ℓ k)
      (∑ i, ((k i : ℝ) / f s i - T) • fderiv ℝ (fun t => f t i) s) s := by
    intro k
    have h :=
      MathlibExt.Biology.PopulationGenetics.DistributionOfFitnessEffects.hasFDerivAt_poissonLogLik
        (E := fun i t => T * f t i) (fun i => (hdiff i).const_mul T)
        (fun i => mul_pos hT (hfs i)) k
    convert h using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_const_mul (hdiff i), smul_smul]
    have hf0 := (hfs i).ne'
    have hT0 := hT.ne'
    congr 1
    field_simp
  have hpos : ∀ k, 0 < p s k := fun k => by
    rw [hlik s hs k]
    exact Finset.prod_pos fun i _ => poissonLik_pos (mul_pos hT (hfs i)) (k i)
  have hpd : ∀ k, DifferentiableAt ℝ (fun t => p t k) s := fun k =>
    ((hℓd k).differentiableAt.exp).congr_of_eventuallyEq (hlog k)
  -- The score: `∑ᵢ (kᵢ / fᵢ(s) - T) ∇fᵢ(s)`.
  let g : Fin N → EuclideanSpace ℝ (Fin D) := fun i => gradient (fun t => f t i) s
  let c : Fin N → (Fin N → ℕ) → ℝ := fun i k => (k i : ℝ) / f s i - T
  have hscore : ∀ k, MathlibExt.Probability.Statistics.VectorInference.score p s k =
      ∑ i, c i k • g i := by
    intro k
    have hloc : (fun t => Real.log (p t k)) =ᶠ[𝓝 s] ℓ k := by
      filter_upwards [hlog k] with t ht
      rw [ht, Real.log_exp]
    rw [MathlibExt.Probability.Statistics.VectorInference.score, gradient, hloc.fderiv_eq,
      (hℓd k).fderiv, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [c, g, gradient]
  -- The law of the counts.
  let V : Ω → Fin N → ℕ := fun ω i => n s i ω
  have hVm : AEMeasurable V (P s) :=
    AEMeasurable.of_eval fun i => (hPoisson s hs i).aemeasurable
  have hlaw : MathlibExt.Probability.Statistics.FisherInformation.lawOf Measure.count p s =
      (P s).map V := by
    refine Measure.ext_iff_singleton.2 fun k => ?_
    rw [MathlibExt.Probability.Statistics.FisherInformation.lawOf,
      withDensity_apply _ (measurableSet_singleton k), lintegral_singleton,
      Measure.count_singleton, mul_one,
      Measure.map_apply_of_aemeasurable hVm (measurableSet_singleton k)]
    have hpre : V ⁻¹' {k} = {ω | ∀ i, n s i ω = k i} := by
      ext ω
      simp [V, funext_iff]
    rw [hpre]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hprob : IsProbabilityMeasure
      (MathlibExt.Probability.Statistics.FisherInformation.lawOf Measure.count p s) := by
    rw [hlaw]
    infer_instance
  have hμ : ∀ i, (((T * f s i).toNNReal : ℝ≥0) : ℝ) = T * f s i := fun i =>
    Real.coe_toNNReal _ (mul_pos hT (hfs i)).le
  have hc : ∀ i, MemLp (c i) 2
      (MathlibExt.Probability.Statistics.FisherInformation.lawOf Measure.count p s) := by
    intro i
    rw [hlaw, memLp_map_measure_iff (measurable_of_countable _).aestronglyMeasurable hVm]
    exact ((poisson_moments (hPoisson s hs i)).1.mul_const (f s i)⁻¹).sub (memLp_const T)
  have hcov : ∀ i j, ∫ k, c i k * c j k
      ∂(MathlibExt.Probability.Statistics.FisherInformation.lawOf Measure.count p s) =
      if i = j then T / f s i else 0 := by
    intro i j
    rw [hlaw, integral_map hVm (measurable_of_countable _).aestronglyMeasurable]
    have h := poisson_cov (fun i => hPoisson s hs i) (hIndep s hs) i j
    simp only [hμ] at h
    have hfi := (hfs i).ne'
    have hfj := (hfs j).ne'
    have e : (fun ω => c i (V ω) * c j (V ω)) = fun ω =>
        ((n s i ω : ℝ) - T * f s i) * ((n s j ω : ℝ) - T * f s j) / (f s i * f s j) := by
      funext ω
      simp only [c, V]
      field_simp
    rw [e, integral_div, h]
    split_ifs with hij
    · subst hij
      field_simp
    · simp
  have hmem : MemLp (MathlibExt.Probability.Statistics.VectorInference.score p s) 2
      (MathlibExt.Probability.Statistics.FisherInformation.lawOf Measure.count p s) := by
    have e : MathlibExt.Probability.Statistics.VectorInference.score p s =
        fun k => ∑ i, c i k • g i := funext hscore
    rw [e]
    exact memLp_finsetSum _ fun i _ => (hc i).smul (memLp_const (p := ⊤) (g i))
  refine ⟨hpos, hpd, hmem, ?_⟩
  refine ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => ?_
  rw [MathlibExt.Probability.Statistics.VectorInference.inner_fisherInformation_apply hmem]
  have hexp : ∀ k, ⟪MathlibExt.Probability.Statistics.VectorInference.score p s k, u⟫ *
      ⟪MathlibExt.Probability.Statistics.VectorInference.score p s k, v⟫ =
      ∑ i, ∑ j, c i k * c j k * (⟪g i, u⟫ * ⟪g j, v⟫) := by
    intro k
    rw [hscore k, sum_inner, sum_inner, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_left]
    ring
  have hint : ∀ i j, Integrable (fun k => c i k * c j k * (⟪g i, u⟫ * ⟪g j, v⟫))
      (MathlibExt.Probability.Statistics.FisherInformation.lawOf Measure.count p s) :=
    fun i j => ((hc i).integrable_mul (hc j)).mul_const _
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  have hinner : ∀ i, ∫ k, ∑ j, c i k * c j k * (⟪g i, u⟫ * ⟪g j, v⟫)
      ∂(MathlibExt.Probability.Statistics.FisherInformation.lawOf Measure.count p s) =
      ∑ j, (if i = j then T / f s i else 0) * (⟪g i, u⟫ * ⟪g j, v⟫) := by
    intro i
    rw [integral_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, hcov]
  simp_rw [hinner]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    smul_apply, FunLike.coe_sum, Finset.sum_apply,
    InnerProductSpace.rankOne_apply, real_inner_smul_left, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [g]
  ring

/-- **Fisher information of an independent Poisson neural population.** Let `model` be a
population tuning model of `N ≥ 1` neurons on an open stimulus set $\Theta \subseteq \mathbb{R}^D$
with exposure $T > 0$ and $C^1$ strictly positive tuning curves $f_i$, and let the spike counts
follow the independent Poisson spike-count encoding model: under the response law `P s` of a
stimulus $s \in \Theta$, the counts `n s i` are independent and `n s i` is Poisson with mean
$T f_i(s)$. Let `p s k` be the probability of the count vector `k` under `P s`, a density with
respect to counting measure on $\mathbb{N}^N$.

1. Scalar stimulus: along every line $x \mapsto x u$ of stimuli (for $D = 1$, $u$ the unit
   vector, this is the scalar stimulus $x$), at every $x$ with $x u \in \Theta$ the Fisher
   information is $T \sum_{i=1}^N f_i'(x)^2 / f_i(x)$, where $f_i'(x)$ is the derivative of
   $x \mapsto f_i(x u)$ and $f_i(x)$ stands for $f_i(x u)$.
2. Vector stimulus: at every $s \in \Theta$ the Fisher information operator is
   $T \sum_{i=1}^N f_i(s)^{-1} \nabla f_i(s) \nabla f_i(s)^\top$.

The Fisher informations are `FisherInformation.fisherInformation` and
`VectorInference.fisherInformation`. Part 1 follows from part 2 by
`VectorInference.inner_fisherInformation_self`. The response law that `model` carries is not
used: the counts' law is the Poisson encoding.

Source: [H. S. Seung and H. Sompolinsky, "Simple models for reading neuronal population
codes"][seung1993simple] (not read; unverified); [P. Dayan and L. F. Abbott, *Theoretical
Neuroscience* (Ch. 3, §3.3, Eqs. (3.44)–(3.45))][dayan2001theoretical]
(not read; unverified). -/
theorem independent_poisson_population_fisher_information
    {D N : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin D))} {T : ℝ}
    {f : EuclideanSpace ℝ (Fin D) → Fin N → ℝ}
    (model : EuclideanPopulationTuningModel D N Θ T f)
    {Ω : Type*} [MeasurableSpace Ω] (P : EuclideanSpace ℝ (Fin D) → Measure Ω)
    [∀ s, IsProbabilityMeasure (P s)] (n : EuclideanSpace ℝ (Fin D) → Fin N → Ω → ℕ)
    (hPoisson : ∀ s ∈ Θ, ∀ i, HasLaw (n s i) (poissonMeasure (T * f s i).toNNReal) (P s))
    (hIndep : ∀ s ∈ Θ, iIndepFun (n s) (P s)) :
    let p : EuclideanSpace ℝ (Fin D) → (Fin N → ℕ) → ℝ :=
      fun s k => (P s).real {ω | ∀ i, n s i ω = k i}
    (∀ (u : EuclideanSpace ℝ (Fin D)) (x : ℝ), x • u ∈ Θ →
      MathlibExt.Probability.Statistics.FisherInformation.fisherInformation Measure.count
          (fun y k => p (y • u) k) x =
        T * ∑ i, deriv (fun y => f (y • u) i) x ^ 2 / f (x • u) i) ∧
    ∀ s ∈ Θ, MathlibExt.Probability.Statistics.VectorInference.fisherInformation Measure.count
        p s =
      T • ∑ i, (f s i)⁻¹ • InnerProductSpace.rankOne ℝ (gradient (fun t => f t i) s)
        (gradient (fun t => f t i) s) := by
  intro p
  -- On `Θ` the count likelihood is the product of the neurons' Poisson likelihoods.
  have hlik : ∀ t ∈ Θ, ∀ k : Fin N → ℕ, p t k = ∏ i, poissonLik (T * f t i) (k i) := by
    intro t ht k
    have hT := model.exposure_pos
    have key := WantedExt.Biology.PoissonSpikeCountEncodingWanted.poisson_spike_count_likelihood
      Θ (Fin N) Ω (fun t => P t.1) (fun _ => T.toNNReal) (fun t i => (f t.1 i).toNNReal)
      (fun t => n t.1)
      (fun t i => by rw [← Real.toNNReal_mul hT.le]; exact hPoisson t.1 t.2 i)
      (fun t => hIndep t.1 t.2) ⟨t, ht⟩ k
    refine key.trans (Finset.prod_congr rfl fun i _ => ?_)
    rw [Real.coe_toNNReal _ hT.le, Real.coe_toNNReal _ (model.positive t ht i).le]
  refine ⟨fun u x hx => ?_, fun s hs => (fisher_at model P n hPoisson hIndep hlik hs).2.2.2⟩
  obtain ⟨hpos, hpd, hmem, hI⟩ := fisher_at model P n hPoisson hIndep hlik hx
  have h1 := MathlibExt.Probability.Statistics.VectorInference.inner_fisherInformation_self
    hpos (measurable_of_countable _) hpd hmem u
  have htrans : MathlibExt.Probability.Statistics.FisherInformation.fisherInformation
      Measure.count (fun y k => p (y • u) k) x =
      MathlibExt.Probability.Statistics.FisherInformation.fisherInformation Measure.count
        (fun t k => p (x • u + t • u) k) 0 := by
    unfold MathlibExt.Probability.Statistics.FisherInformation.fisherInformation
    congr 1
    funext k
    have e1 : deriv (fun θ' : ℝ => p (x • u + θ' • u) k) 0 =
        deriv (fun y : ℝ => p (y • u) k) x := by
      have h := deriv_comp_const_add (fun y : ℝ => p (y • u) k) x (0 : ℝ)
      rw [add_zero] at h
      rw [← h]
      congr 1
      funext θ'
      exact (congrArg (fun z => p z k) (add_smul x θ' u)).symm
    simp only [e1, zero_smul, add_zero]
  have hd : ∀ i, deriv (fun y => f (y • u) i) x = ⟪gradient (fun t => f t i) (x • u), u⟫ := by
    intro i
    rw [inner_gradient_left]
    have hfd : DifferentiableAt ℝ (fun t => f t i) (x • u) :=
      ((model.regularity i).differentiableOn one_ne_zero).differentiableAt
        (model.domain_open.mem_nhds hx)
    have hl : HasDerivAt (fun y : ℝ => y • u) u x := by
      simpa using (hasDerivAt_id x).smul_const u
    exact (hfd.hasFDerivAt.comp_hasDerivAt x hl).deriv
  rw [htrans, ← h1, hI]
  simp only [hd, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    InnerProductSpace.rankOne_apply, real_inner_smul_left, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Domains.Biology.Neuroscience.PoissonPopulationFisher
