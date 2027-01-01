/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SequenceCenterBirthDeathKernels

/-!
# Birth–death sampler for the sequence-center Gaussian mixture

The complete transition factors through the count chain after one step. We lift its stationarity
and convergence to the labeled state space using the conditional laws on count slices.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.SequenceCenterGaussianMixtureWanted

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.ComputationalBiology.SequenceCenterGaussianMixture
open scoped ENNReal NNReal

namespace Sampler

open Matrix Filter

variable {N : ℕ} {π : Fin N → ℝ} {ρ : Fin N → Measure (SamplerState N)}
    {K : Kernel (SamplerState N) (SamplerState N)} {L U : ℝ}

private lemma advance (hp : ∀ i, 0 < π i) (hm : ∀ i, IsProbabilityMeasure (ρ i))
    (hv : ∀ i, ∀ᵐ s ∂ρ i, Valid L U (parameters s) ∧ s.1 = i.val)
    (hk : ∀ s, Valid L U (parameters s) → ∀ i : Fin N, s.1 = i.val → K s = mix (transition π i) ρ)
    {p : Fin N → ℝ} (h : ∀ i, 0 ≤ p i) :
    (mix p ρ).bind K = mix (p ᵥ* transition π) ρ := by
  ext A hA
  have he (i) : ∫⁻ s, K s A ∂ρ i = mix (transition π i) ρ A := by
    calc ∫⁻ s, K s A ∂ρ i = ∫⁻ _, mix (transition π i) ρ A ∂ρ i := by
          exact lintegral_congr_ae ((hv i).mono fun s h => congrArg (fun m => m A)
            (hk s h.1 i h.2))
      _ = _ := by simp
  rw [Measure.bind_apply hA K.measurable.aemeasurable, mix, lintegral_sum_measure, tsum_fintype]
  simp only [lintegral_smul_measure, smul_eq_mul, he, mix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vecMul, dotProduct, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (h i) (nonneg_of_mem_rowStochastic (stochastic hp))), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.ofReal_mul (h i), mul_assoc]

private lemma powers (hp : ∀ i, 0 < π i) (hm : ∀ i, IsProbabilityMeasure (ρ i))
    (hv : ∀ i, ∀ᵐ s ∂ρ i, Valid L U (parameters s) ∧ s.1 = i.val)
    (hk : ∀ s, Valid L U (parameters s) → ∀ i : Fin N, s.1 = i.val → K s = mix (transition π i) ρ)
    {s : SamplerState N} (hs : Valid L U (parameters s)) (i : Fin N) (hi : s.1 = i.val)
    (n : ℕ) (hn : 0 < n) : (K ^ n) s = mix ((transition π ^ n) i) ρ := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa using hk s hs i hi
    | succ n =>
      rw [pow_succ' K]
      change (K ∘ₖ (K ^ (n + 1))) s = _
      rw [Kernel.comp_apply, ih (by omega), advance hp hm hv hk
        (fun j => nonneg_of_mem_rowStochastic (pow_mem (stochastic hp) (n + 1))),
        pow_succ (transition π) (n + 1)]
      rfl

lemma sampler {X : Type*} (D : X → X → ℝ) (x : Fin N → X) (hN : 0 < N) {r : ℝ≥0}
    {γ α β c : ℝ} (hc : 0 < c) (hLU : L < U) (hp : ∀ i, 0 < π i) (hs : ∑ i, π i = 1)
    (ha : augmentedPosterior r D x γ α β L U = mix π ρ) (hm : ∀ i, IsProbabilityMeasure (ρ i))
    (hv : ∀ i, ∀ᵐ s ∂ρ i, Valid L U (parameters s) ∧ s.1 = i.val) :
    letI := proposal_markov D x hN hc hLU
    let Q := proposal D x hN L U c
    let B := corrected hN π Q
    let G := refresh hN ρ
    IsSampler r D x γ α β L U (G ∘ₖ B) B Q G (acceptance hN π) := by
  have hQ := proposal_markov D x hN hc hLU
  let Q := proposal D x hN L U c
  let B := corrected hN π Q
  let G := refresh hN ρ
  let K := G ∘ₖ B
  have hb : IsMarkovKernel B := corrected_markov hN hp Q
  have hg : IsMarkovKernel G := ⟨fun s => hm (index hN s)⟩
  have hk (s : SamplerState N) (hv' : Valid L U (parameters s)) (i : Fin N) (hi : s.1 = i.val) :
      K s = mix (transition π i) ρ := by
    have he : index hN s = i := Fin.ext ((index_value hN hv').trans hi)
    exact (iteration D x hN hp hc hLU ρ hv').trans (by rw [he])
  refine ⟨proposal_markov D x hN hc hLU, hb, hg, inferInstance, acceptance_measurable _ _,
    fun _ _ => ENNReal.ofReal_le_one.mpr (accept_bounds hp _ _).2, fun _ => rfl, rfl, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha]
    exact (advance hp hm hv hk (fun i => (hp i).le)).trans (by rw [stationary hp])
  · intro s h
    rw [ha]
    apply (mix_tendsto hN hp hs ρ hm (index hN s)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [powers hp hm hv hk h (index hN s) (index_value hN h).symm n hn]
  · intro s h
    exact (proposal_support D x hN hc hLU h).mono fun t ht =>
      ⟨ht.1, ht.2, ENNReal.ofReal_pos.mpr (accept_bounds hp _ _).1⟩
  · intro s h
    exact (hv (index hN s)).mono fun t ht => ⟨ht.1, ht.2.trans (index_value hN h)⟩
  · intro s h
    change ∀ᵐ t ∂K s, _
    rw [hk s h (index hN s) (index_value hN h).symm]
    apply Measure.ae_sum_iff.mpr
    intro j
    by_cases hz : transition π (index hN s) j = 0
    · simp [hz]
    have he := (moves hp _ _).mp (lt_of_le_of_ne
      (nonneg_of_mem_rowStochastic (stochastic hp)) (Ne.symm hz))
    rw [index_value hN h] at he
    apply Measure.ae_smul_measure
    exact (hv j).mono fun t ht => ⟨ht.1, by rw [IsMove, ht.2]; exact he⟩
  · exact fun _ h _ hi => (proposal_birth D x hN hc hLU h hi).1
  · exact fun _ h hn => proposal_death D x hN c hLU h hn
  · exact fun _ h _ j hi => (proposal_birth D x hN hc hLU h hi).2 j

end Sampler

open Sampler

-- In `IsSampler`, the birth conditions apply to starts `s` with `Valid L U (parameters s)`.
-- For `Q s`-almost every proposal, a birth preserves the existing centers. The comparison of
-- birth masses is only between indices not already used as centers in `s`.
/-- **CROP distance-based Gaussian mixture with sequence centers and birth–death sampling.**
For nonempty observations and a nonnegative dissimilarity in percent supplied by banded
pairwise alignment, use `joint`, `kernel`, `likelihood`, `labelProb` and `condLikelihood` of
`Domains.Biology.ComputationalBiology.SequenceCenterGaussianMixture`. The weights have its
symmetric Dirichlet prior, the variances its independent restricted inverse-gamma priors,
and centers its uniform prior without replacement on observation indices. The positive
component count has Poisson weights at `n + 1`; zero and counts exceeding the sample size
have zero posterior mass. Positive hyperparameters and `0 < L < U` ensure normalization.

The requested data are a birth/death proposal `Q`, its accepted transition `B`, a fixed-count
update kernel `G`, and the complete iteration `K = G ∘ₖ B`, satisfying `IsSampler`. The
sampler records the current labels and targets `augmentedPosterior`, whose conditional label
law uses the responsibilities; its parameter marginal is `jointPosterior`. Birth
mass is nonincreasing in the density at each sequence's assigned center with its assigned
cluster's variance, rather than ordered by raw distance across different clusters. The
birth/death stage preserves existing centers when adding a proposed center, while the
subsequent fixed-count stage may update all centers, weights, variances and labels.

The complete chain is stationary for the augmented posterior and converges to it in total
variation from every valid labeled start. This is an interface specification of the page's
ergodic birth–death MCMC procedure: no particular proposal formula, continuous-time clock,
convergence rate or global maximizer is asserted. The density identity fixes the
parameter-marginal `posteriorScore`. A finite trajectory of `K`, started at a valid state, is
summarized by `otuState`, which drops the burn-in prefix and selects the greatest parameter
posterior density among retained iterations, marginalizing labels for scoring. The selected
state's component count, centers and parameters define the OTUs.

The settings `[1, 9/4]` and `[9/4, 25/4]` give standard deviation intervals `[1, 3/2]` and
`[3/2, 5/2]` by `sqrt_mem_Icc_one_iff` and `sqrt_mem_Icc_nine_quarters_iff`. The reported
resolutions are about 3% and 5%, respectively, rather than exact dissimilarity cutoffs.
Repeated sequence values remain allowed: without replacement refers to observation indices.

Sources: X. Hao, R. Jiang and T. Chen, *Bioinformatics* 27 (2011), 611–618, Methods,
"Gaussian mixture model", "The birth–death process" and "Prior setting",
<https://doi.org/10.1093/bioinformatics/btq725>, PMCID PMC3042185;
M. Stephens, *Annals of Statistics* 28 (2000), 40–74,
<https://doi.org/10.1214/aos/1016120364>. -/
public noncomputable def birthDeathSampler {X : Type*} {N : ℕ} (D : X → X → ℝ)
    (x : Fin N → X) (hN : 0 < N) (hD : ∀ i j, 0 ≤ D (x i) (x j))
    (r : ℝ≥0) (hr : 0 < r) (γ α β L U : ℝ)
    (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) (hL : 0 < L) (hLU : L < U) :
    {p : Kernel (SamplerState N) (SamplerState N) ×
        Kernel (SamplerState N) (SamplerState N) ×
        Kernel (SamplerState N) (SamplerState N) ×
        Kernel (SamplerState N) (SamplerState N) ×
        (SamplerState N → SamplerState N → ℝ≥0∞) //
      IsSampler r D x γ α β L U p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 ∧
        IsProbabilityMeasure (jointPosterior r D x γ α β L U) ∧
        IsProbabilityMeasure (augmentedPosterior r D x γ α β L U) ∧
        (augmentedPosterior r D x γ α β L U).map parameters =
          jointPosterior r D x γ α β L U ∧
        jointPosterior r D x γ α β L U = (referenceMeasure N).withDensity
          (fun s => posteriorScore r D x γ α β L U s /
            ∑' n, clusterWeight r D x γ α β L U n)} := by
  let hj := joint_decomposition D x hN hr hγ hα hβ hL hLU
  let π := hj.choose
  have hj' := hj.choose_spec.choose_spec
  have ha := augment D x hL hj'.1 hj'.2.1 hj'.2.2.1 hj'.2.2.2.1 hj'.2.2.2.2
  let ρ := ha.2.2.2.choose
  have ha' := ha.2.2.2.choose_spec
  let c := 1 + ∑ i, ∑ j, D (x i) (x j)
  have hc : 0 < c := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hD i j)
  let Q := proposal D x hN L U c
  letI : IsMarkovKernel Q := proposal_markov D x hN hc hLU
  let B := corrected hN π Q
  let G := refresh hN ρ
  exact ⟨(G ∘ₖ B, B, Q, G, acceptance hN π),
    sampler D x hN hc hLU hj'.1 hj'.2.1 ha'.1 ha'.2.1 ha'.2.2,
    ha.1, ha.2.1, ha.2.2.1, density r D x hγ hα hβ hL hLU⟩

end WantedExt.Biology.SequenceCenterGaussianMixtureWanted
