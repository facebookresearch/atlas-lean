/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bayesian.DirichletMultinomial
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Dynamics.Ergodic.Ergodic
import Domains.Biology.Transcriptomics.ConsistentGroupIsoformProportions
import MathlibExt.Dynamics.Ergodic.BernoulliShift
import MathlibExt.Dynamics.Ergodic.ErgodicStructure

/-! # Consistent-group estimation of isoform proportions

The MSIQ model of W. V. Li, A. Zhao, S. Zhang and J. J. Li for `D` RNA-seq samples, finitely
many reads and `n + 1` isoforms: the posterior `msiqPosterior` of the consistent-group probability
`γ`, the consistency indicators `E`, the read origins `Z`, the shared proportions `α` and the
sample-specific proportions `β`, the collapsed Gibbs sweep `gibbsSweep` on `(γ, E, Z)`, and the
average `iterationAverage` of the Dirichlet posterior means `pooledEstimate` of `α` along a path
of the sampler. These definitions moved here from `WantedExt` with their names unchanged.

## Main results

* `integral_pooledEstimate`: `α_j` and the pooled estimate of the discrete state have the same
  integral under `msiqPosterior`; when the evidence is positive and finite, these integrals are
  posterior means. Given `(γ, E, Z)`, the weight on `α` is `Dir(λ)` times the monomial
  `∏ₖ αₖ ^ cₖ` in the pooled counts `c`, so by Dirichlet–multinomial conjugacy
  (`withDensity_prod_pow_dirichletMeasure`) the conditional mean of `α_j` is
  `(λ_j + c_j) / (∑ₖ λₖ + ∑ₖ cₖ)`; the factors for `γ`, the reads and every `β d` do not depend
  on `α` and cancel.
* `tendsto_average_of_ergodic`: along a path whose law makes the left shift ergodic, averages of a
  bounded measurable function of the states converge almost surely to its mean under the law of the
  first state, by Birkhoff's pointwise ergodic theorem
  (`StatMech.BirkhoffAE.tendsto_birkhoffAverage_condExp_ae`).
* `iterationAverage_tendsto_of_ergodic` and `iterationAverage_tendsto_posterior_mean`: the
  average MSIQ estimate converges almost surely to the posterior mean of `α` (Li et al., Lemma 2.1).
  The proof uses only the ergodicity of the shift and the law of the first state; the hypotheses
  of `iterationAverage_tendsto_posterior_mean` on the Gibbs structure of the path, on `D`, on the
  Beta parameters, on the read likelihoods and on the evidence are not needed.

## References

* W. V. Li, A. Zhao, S. Zhang and J. J. Li, "MSIQ: Joint Modeling of Multiple RNA-seq Samples for
  Accurate Isoform Quantification" (2016), Section 2, Lemma 2.1,
  https://doi.org/10.48550/arXiv.1603.05915.
-/

@[expose] public section

namespace WantedExt.Biology.ConsistentGroupIsoformWanted

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bayesian
open scoped ENNReal

/-- A read is indexed by its sample and its position within that sample. -/
abbrev ReadIndex {D : ℕ} (N : Fin D → ℕ) := Σ d, Fin (N d)

/-- A state `(γ, E, Z)` of the collapsed Gibbs chain: the consistent-group probability `γ`, the
indicator `E d` that sample `d` is in the consistent group, and the isoform origin `Z r ∈ {0, …, n}`
of every read `r`; the `n + 1` labels stand for the source's `J` isoforms. -/
abbrev State (n D : ℕ) (N : Fin D → ℕ) :=
  ℝ × (Fin D → Bool) × (ReadIndex N → Fin (n + 1))

abbrev FullState (n D : ℕ) (N : Fin D → ℕ) :=
  State n D N × (Fin (n + 1) → ℝ) × (Fin D → Fin (n + 1) → ℝ)

def proportions {n D : ℕ} {N : Fin D → ℕ} (x : FullState n D N) (d : Fin D) :
    Fin (n + 1) → ℝ :=
  if x.1.2.1 d then x.2.1 else x.2.2 d

/-- Product priors for `γ`, `α` and the sample-specific `β`, with counting measures
on indicators and read origins; their conditional probabilities enter `jointWeight`. -/
noncomputable def baseMeasure {n D : ℕ} (N : Fin D → ℕ)
    (lam : Fin (n + 1) → ℝ) (a b : ℝ) : Measure (FullState n D N) :=
  ((betaMeasure a b).prod (Measure.count.prod Measure.count)).prod
    ((dirichletMeasure lam).prod (Measure.pi fun _ : Fin D ↦ dirichletMeasure lam))

/-- For a full state `((γ, E, Z), α, β)`, the product
`∏_d ENNReal.ofReal (if E d then γ else 1 − γ) · ∏_d P(Z^{(d)} | τ^{(d)}) · ∏_r L r (Z r)`,
where `τ^{(d)} = α` if `E d` and `β d` otherwise, and `P(Z^{(d)} | τ^{(d)})` is
`categoricalSeqKernel` evaluated at the origins of sample `d`; `L r j` is the generative
likelihood of the observed read `r` under isoform `j`. -/
noncomputable def jointWeight {n D : ℕ} {N : Fin D → ℕ}
    (L : ReadIndex N → Fin (n + 1) → ℝ≥0∞) (x : FullState n D N) : ℝ≥0∞ :=
  (∏ d, ENNReal.ofReal (if x.1.2.1 d then x.1.1 else 1 - x.1.1)) *
    (∏ d, categoricalSeqKernel n (N d) (proportions x d)
      {fun i ↦ x.1.2.2 ⟨d, i⟩}) * ∏ r, L r (x.1.2.2 r)

noncomputable def jointMeasure {n D : ℕ} (N : Fin D → ℕ)
    (lam : Fin (n + 1) → ℝ) (a b : ℝ)
    (L : ReadIndex N → Fin (n + 1) → ℝ≥0∞) : Measure (FullState n D N) :=
  (baseMeasure N lam a b).withDensity (jointWeight L)

/-- The MSIQ posterior conditional on the observed reads, normalized by their evidence. -/
noncomputable def msiqPosterior {n D : ℕ} (N : Fin D → ℕ)
    (lam : Fin (n + 1) → ℝ) (a b : ℝ)
    (L : ReadIndex N → Fin (n + 1) → ℝ≥0∞) : Measure (FullState n D N) :=
  (jointMeasure N lam a b L Set.univ)⁻¹ • jointMeasure N lam a b L

/-- Resample the erased coordinate from its full conditional under the collapsed posterior.
For `pi`-almost every state the new state almost surely keeps every coordinate that is not erased,
including the continuous `γ` when another coordinate is erased. -/
noncomputable def resample {n D : ℕ} {N : Fin D → ℕ}
    (pi : Measure (State n D N)) [IsProbabilityMeasure pi]
    (erase : State n D N → State n D N) (h : Measurable erase) :
    Kernel (State n D N) (State n D N) :=
  (Kernel.deterministic erase h)†pi ∘ₖ Kernel.deterministic erase h

/-- One collapsed Gibbs sweep updates `γ`, every read origin, then every indicator.
The finite lists fix a scan order; each coordinate is visited once per sweep. -/
noncomputable def gibbsSweep {n D : ℕ} {N : Fin D → ℕ}
    (pi : Measure (State n D N)) [IsProbabilityMeasure pi] :
    Kernel (State n D N) (State n D N) := by
  classical
  let kg := resample pi (fun s ↦ (0, s.2)) (by fun_prop)
  let kz := (Finset.univ : Finset (ReadIndex N)).toList.map fun r ↦
    resample pi (fun s ↦ (s.1, s.2.1, Function.update s.2.2 r 0)) (by fun_prop)
  let ke := (Finset.univ : Finset (Fin D)).toList.map fun d ↦
    resample pi (fun s ↦ (s.1, Function.update s.2.1 d false, s.2.2)) (by fun_prop)
  exact (kg :: kz ++ ke).foldl (fun k u ↦ u ∘ₖ k) Kernel.id

def pooledCount {n D : ℕ} {N : Fin D → ℕ} (s : State n D N)
    (j : Fin (n + 1)) : ℕ :=
  ∑ d, if s.2.1 d then counts (fun i : Fin (N d) ↦ s.2.2 ⟨d, i⟩) j else 0

def pooledSize {n D : ℕ} {N : Fin D → ℕ} (s : State n D N) : ℕ :=
  ∑ d, if s.2.1 d then N d else 0

/-- Dirichlet posterior mean from the pooled consistent-group counts, including an empty group.
Conjugacy is supplied by `posterior_categoricalSeqKernel_dirichletMeasure`. -/
noncomputable def pooledEstimate {n D : ℕ} {N : Fin D → ℕ}
    (lam : Fin (n + 1) → ℝ) (s : State n D N) (j : Fin (n + 1)) : ℝ :=
  (lam j + pooledCount s j) / ((∑ k, lam k) + pooledSize s)

noncomputable def iterationAverage {n D : ℕ} {N : Fin D → ℕ}
    (lam : Fin (n + 1) → ℝ) (p : ℕ → State n D N) (burn T : ℕ)
    (j : Fin (n + 1)) : ℝ :=
  (∑ t ∈ Finset.range T, pooledEstimate lam (p (burn + t + 1)) j) / T


/-! ### Ergodic averages along a stationary path -/

section Birkhoff

open Filter Topology MathlibExt.Dynamics.Ergodic.BernoulliShift

variable {S : Type*} [MeasurableSpace S]

/-- **Ergodic averages of a bounded measurable function along a stationary ergodic path.** Let `P`
be a probability measure on paths `ℕ → S` for which the left shift is ergodic, and let `f` be a
bounded measurable real function on `S`. Then for every `burn`, almost surely the averages
`(1/T) ∑_{t < T} f (p (burn + t + 1))` converge to the mean of `f` under the law of `p 0`. -/
theorem tendsto_average_of_ergodic (P : Measure (ℕ → S)) [IsProbabilityMeasure P]
    (h_ergodic : Ergodic (fun p : ℕ → S ↦ fun t ↦ p (t + 1)) P) {f : S → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ s, |f s| ≤ C) (burn : ℕ) :
    ∀ᵐ p ∂P, Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.range T, f (p (burn + t + 1))) / T) atTop
      (𝓝 (∫ s, f s ∂P.map (fun p ↦ p 0))) := by
  have hshift : (fun p : ℕ → S ↦ fun t ↦ p (t + 1)) = shift := by
    funext p t
    exact (shift_apply p t).symm
  rw [hshift] at h_ergodic
  have hTm : MeasurePreserving shift P P := h_ergodic.toMeasurePreserving
  set g : (ℕ → S) → ℝ := fun p ↦ f (p (burn + 1)) with hg
  have hgm : Measurable g := hf.comp (measurable_pi_apply _)
  have hgi : Integrable g P :=
    Integrable.of_bound hgm.aestronglyMeasurable C (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]; exact hC _)
  have hmean : ∫ p, g p ∂P = ∫ s, f s ∂P.map (fun p ↦ p 0) := by
    have hmap : P.map (fun p ↦ p (burn + 1)) = P.map (fun p ↦ p 0) := by
      have hit := (hTm.iterate (burn + 1)).map_eq
      have hcomp : (fun p : ℕ → S ↦ p (burn + 1)) = (fun p ↦ p 0) ∘ shift^[burn + 1] := by
        funext p
        rw [Function.comp_apply, shift_iterate_apply, zero_add]
      rw [hcomp, ← Measure.map_map (measurable_pi_apply 0) (hTm.iterate _).measurable, hit]
    rw [← hmap, integral_map (measurable_pi_apply _).aemeasurable hf.aestronglyMeasurable]
  filter_upwards [StatMech.BirkhoffAE.tendsto_birkhoffAverage_condExp_ae hTm hgi,
    StatMech.ErgodicStructure.condExp_invariants_ae_eq_mean (f := g) h_ergodic] with p hp hpe
  rw [hpe, hmean] at hp
  refine hp.congr fun n ↦ ?_
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [hg, shift_iterate_apply]
  congr 2
  omega

end Birkhoff


/-! ### The posterior mean of `α` through the pooled estimate -/

section Conjugacy

open Domains.Biology.Transcriptomics.ConsistentGroupIsoformProportions (ReadData)

variable {n D : ℕ} {N : Fin D → ℕ}

private theorem sum_pooledCount (s : State n D N) : ∑ k, pooledCount s k = pooledSize s :=
  ReadData.sum_pooledCounts ⟨N, fun _ _ _ ↦ 0⟩ (fun d i ↦ s.2.2 ⟨d, i⟩) s.2.1

/-- The pooled estimate is one draw's proportions in `ConsistentGroupIsoformProportions`; the read
likelihoods, set to `0` here, do not enter. -/
private theorem pooledEstimate_eq_consistentDraw (lam : Fin (n + 1) → ℝ) (s : State n D N)
    (j : Fin (n + 1)) :
    pooledEstimate lam s j = ReadData.consistentDraw (⟨N, fun _ _ _ ↦ 0⟩ : ReadData (Fin D) n) lam
      (fun d i ↦ s.2.2 ⟨d, i⟩) s.2.1 j := by
  simp only [pooledEstimate, pooledSize, ReadData.consistentDraw, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_zero]
  rfl

private theorem pooledEstimate_pos {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (s : State n D N) (j : Fin (n + 1)) : 0 < pooledEstimate lam s j := by
  rw [pooledEstimate_eq_consistentDraw]
  exact ReadData.consistentDraw_pos _ hlam _ _ j

private theorem pooledEstimate_le_one {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (s : State n D N) (j : Fin (n + 1)) : pooledEstimate lam s j ≤ 1 := by
  rw [pooledEstimate_eq_consistentDraw]
  exact (Finset.single_le_sum (fun k _ ↦ (ReadData.consistentDraw_pos _ hlam _ _ k).le)
    (Finset.mem_univ j)).trans_eq (ReadData.sum_consistentDraw _ hlam _ _)

open Classical in
/-- The factor of `jointWeight` that depends on `α`. -/
noncomputable def alphaFactor (s : State n D N) (α : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  ∏ d, if s.2.1 d then categoricalSeqKernel n (N d) α {fun i ↦ s.2.2 ⟨d, i⟩} else 1

open Classical in
/-- The factor of `jointWeight` that depends on the sample-specific `β`. -/
noncomputable def betaFactor (s : State n D N) (β : Fin D → Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  ∏ d, if s.2.1 d then 1 else categoricalSeqKernel n (N d) (β d) {fun i ↦ s.2.2 ⟨d, i⟩}

/-- The factor of `jointWeight` that depends on neither `α` nor `β`. -/
noncomputable def stateFactor (L : ReadIndex N → Fin (n + 1) → ℝ≥0∞) (s : State n D N) :
    ℝ≥0∞ :=
  (∏ d, ENNReal.ofReal (if s.2.1 d then s.1 else 1 - s.1)) * ∏ r, L r (s.2.2 r)

theorem jointWeight_eq (L : ReadIndex N → Fin (n + 1) → ℝ≥0∞) (s : State n D N)
    (y : (Fin (n + 1) → ℝ) × (Fin D → Fin (n + 1) → ℝ)) :
    jointWeight L (s, y) = stateFactor L s * (alphaFactor s y.1 * betaFactor s y.2) := by
  classical
  have h : ∀ d, categoricalSeqKernel n (N d) (proportions (s, y) d) {fun i ↦ s.2.2 ⟨d, i⟩} =
      (if s.2.1 d then categoricalSeqKernel n (N d) y.1 {fun i ↦ s.2.2 ⟨d, i⟩} else 1) *
        (if s.2.1 d then 1 else categoricalSeqKernel n (N d) (y.2 d) {fun i ↦ s.2.2 ⟨d, i⟩}) := by
    intro d
    unfold proportions
    split_ifs <;> simp
  unfold jointWeight stateFactor alphaFactor betaFactor
  simp only [h, Finset.prod_mul_distrib]
  ring

/-- On probability vectors, the `α` factor is the monomial with exponents the pooled counts. -/
theorem alphaFactor_eq {α : Fin (n + 1) → ℝ} (hα : α ∈ probVectors n) (s : State n D N) :
    alphaFactor s α = ∏ k, ENNReal.ofReal (α k) ^ pooledCount s k := by
  classical
  have h : ∀ d, (if s.2.1 d then categoricalSeqKernel n (N d) α {fun i ↦ s.2.2 ⟨d, i⟩} else 1) =
      ∏ k, ENNReal.ofReal (α k) ^
        (if s.2.1 d then counts (fun i : Fin (N d) ↦ s.2.2 ⟨d, i⟩) k else 0) := by
    intro d
    split_ifs
    · rw [categoricalSeqKernel_apply hα, seqLikelihood_eq_prod_pow]
    · simp
  unfold alphaFactor
  simp only [h]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

theorem measurable_alphaFactor (s : State n D N) : Measurable (alphaFactor s) := by
  classical
  refine Finset.measurable_prod _ fun d _ ↦ ?_
  split_ifs
  · exact Kernel.measurable_coe _ (measurableSet_singleton _)
  · exact measurable_const

theorem measurable_betaFactor (s : State n D N) : Measurable (betaFactor s) := by
  classical
  refine Finset.measurable_prod _ fun d _ ↦ ?_
  split_ifs
  · exact measurable_const
  · exact (Kernel.measurable_coe _ (measurableSet_singleton _)).comp (measurable_pi_apply d)

/-- **Conjugacy for the `α` factor.** Integrating `α_j` against the `α` factor and the
`Dir(λ)` prior gives the pooled estimate times the integral of the factor. -/
theorem lintegral_alphaFactor_mul {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (s : State n D N) (j : Fin (n + 1)) :
    ∫⁻ α, alphaFactor s α * ENNReal.ofReal (α j) ∂dirichletMeasure lam =
      ENNReal.ofReal (pooledEstimate lam s j) * ∫⁻ α, alphaFactor s α ∂dirichletMeasure lam := by
  set k : Fin (n + 1) → ℕ := fun i ↦ pooledCount s i with hk
  have hlamk : ∀ i, 0 < lam i + k i := fun i ↦ by have := hlam i; positivity
  have := isProbabilityMeasure_dirichletMeasure hlamk
  have hmono : Measurable fun α : Fin (n + 1) → ℝ ↦ ∏ i, ENNReal.ofReal (α i) ^ k i :=
    Finset.measurable_prod _ fun i _ ↦
      (ENNReal.measurable_ofReal.comp (measurable_pi_apply i)).pow_const _
  have hae : ∀ᵐ α ∂dirichletMeasure lam, alphaFactor s α = ∏ i, ENNReal.ofReal (α i) ^ k i := by
    filter_upwards [ae_mem_probVectors lam] with α hα
    exact alphaFactor_eq hα s
  have h1 : ∫⁻ α, alphaFactor s α * ENNReal.ofReal (α j) ∂dirichletMeasure lam =
      ENNReal.ofReal (multiBeta (fun i ↦ lam i + k i) / multiBeta lam) *
        ENNReal.ofReal ((lam j + k j) / ∑ i, (lam i + k i)) := by
    calc ∫⁻ α, alphaFactor s α * ENNReal.ofReal (α j) ∂dirichletMeasure lam
        = ∫⁻ α, (∏ i, ENNReal.ofReal (α i) ^ k i) * ENNReal.ofReal (α j) ∂dirichletMeasure lam :=
          lintegral_congr_ae (hae.mono fun α hα ↦ by simp only [hα])
      _ = ∫⁻ α, ENNReal.ofReal (α j) ∂(dirichletMeasure lam).withDensity
            (fun α ↦ ∏ i, ENNReal.ofReal (α i) ^ k i) :=
          (lintegral_withDensity_eq_lintegral_mul _ hmono
            (ENNReal.measurable_ofReal.comp (measurable_pi_apply j))).symm
      _ = ENNReal.ofReal (multiBeta (fun i ↦ lam i + k i) / multiBeta lam) *
            ∫⁻ α, ENNReal.ofReal (α j) ∂dirichletMeasure (fun i ↦ lam i + k i) := by
          rw [withDensity_prod_pow_dirichletMeasure hlam k, lintegral_smul_measure, smul_eq_mul]
      _ = _ := by rw [lintegral_dirichletMeasure_apply hlamk j]
  have h2 : ∫⁻ α, alphaFactor s α ∂dirichletMeasure lam =
      ENNReal.ofReal (multiBeta (fun i ↦ lam i + k i) / multiBeta lam) := by
    rw [lintegral_congr_ae hae, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      withDensity_prod_pow_dirichletMeasure hlam k, smul_apply, measure_univ,
      smul_eq_mul, mul_one]
  have h3 : (lam j + k j) / ∑ i, (lam i + k i) = pooledEstimate lam s j := by
    rw [Finset.sum_add_distrib, pooledEstimate, ← sum_pooledCount s]
    push_cast
    rfl
  rw [h1, h2, h3, mul_comm]

end Conjugacy


/-! ### Measurability and the identity of posterior means -/

section Posterior

open Filter Topology

variable {n D : ℕ} {N : Fin D → ℕ}

theorem measurable_stateFactor (L : ReadIndex N → Fin (n + 1) → ℝ≥0∞) :
    Measurable (stateFactor L : State n D N → ℝ≥0∞) := by
  classical
  refine measurable_from_prod_countable_left fun e ↦ ?_
  simp only [stateFactor]
  refine Measurable.mul (Finset.measurable_prod _ fun d _ ↦ ?_) measurable_const
  refine ENNReal.measurable_ofReal.comp ?_
  by_cases h : e.1 d
  · simp only [h, ite_true]
    exact measurable_id'
  · simp only [h]
    exact measurable_const.sub measurable_id'

theorem measurable_pooledEstimate (lam : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    Measurable fun s : State n D N ↦ pooledEstimate lam s j :=
  (measurable_of_countable fun e ↦ pooledEstimate lam ((0 : ℝ), e) j).comp measurable_snd

theorem measurable_jointWeight (L : ReadIndex N → Fin (n + 1) → ℝ≥0∞) :
    Measurable (jointWeight L : FullState n D N → ℝ≥0∞) := by
  have hA : Measurable fun x : FullState n D N ↦ alphaFactor x.1 x.2.1 := by
    have hG : Measurable fun q : (Fin (n + 1) → ℝ) ×
        ((Fin D → Bool) × (ReadIndex N → Fin (n + 1))) ↦ alphaFactor ((0 : ℝ), q.2) q.1 :=
      measurable_from_prod_countable_left fun e ↦ measurable_alphaFactor ((0 : ℝ), e)
    exact hG.comp (measurable_fst.comp measurable_snd |>.prodMk
      (measurable_snd.comp measurable_fst))
  have hB : Measurable fun x : FullState n D N ↦ betaFactor x.1 x.2.2 := by
    have hG : Measurable fun q : (Fin D → Fin (n + 1) → ℝ) ×
        ((Fin D → Bool) × (ReadIndex N → Fin (n + 1))) ↦ betaFactor ((0 : ℝ), q.2) q.1 :=
      measurable_from_prod_countable_left fun e ↦ measurable_betaFactor ((0 : ℝ), e)
    exact hG.comp (measurable_snd.comp measurable_snd |>.prodMk
      (measurable_snd.comp measurable_fst))
  have h : (jointWeight L : FullState n D N → ℝ≥0∞) = fun x ↦
      stateFactor L x.1 * (alphaFactor x.1 x.2.1 * betaFactor x.1 x.2.2) := by
    funext x
    exact jointWeight_eq L x.1 x.2
  rw [h]
  exact ((measurable_stateFactor L).comp measurable_fst).mul (hA.mul hB)

private theorem lintegral_const_mul_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] (c : ℝ≥0∞) {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ y, c * (f y.1 * g y.2) ∂μ.prod ν = c * ((∫⁻ x, f x ∂μ) * ∫⁻ y, g y ∂ν) := by
  rw [lintegral_const_mul c (f := fun y : α × β ↦ f y.1 * g y.2)
      ((hf.comp measurable_fst).mul (hg.comp measurable_snd)),
    lintegral_prod_mul hf.aemeasurable hg.aemeasurable]

/-- **The pooled estimate integrates to the posterior mean, before normalizing.** Against the
base measure, the joint weight times `α_j` and the joint weight times the pooled estimate of the
discrete state have the same integral. -/
theorem lintegral_jointWeight_mul_pooledEstimate {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (a b : ℝ) (L : ReadIndex N → Fin (n + 1) → ℝ≥0∞) (j : Fin (n + 1)) :
    ∫⁻ x, jointWeight L x * ENNReal.ofReal (pooledEstimate lam x.1 j) ∂baseMeasure N lam a b =
      ∫⁻ x, jointWeight L x * ENNReal.ofReal (x.2.1 j) ∂baseMeasure N lam a b := by
  have := isProbabilityMeasure_dirichletMeasure hlam
  have hα : Measurable fun α : Fin (n + 1) → ℝ ↦ ENNReal.ofReal (α j) :=
    ENNReal.measurable_ofReal.comp (measurable_pi_apply j)
  unfold baseMeasure
  rw [lintegral_prod (fun x : FullState n D N ↦
      jointWeight L x * ENNReal.ofReal (pooledEstimate lam x.1 j))
      ((measurable_jointWeight L).mul (ENNReal.measurable_ofReal.comp
        ((measurable_pooledEstimate lam j).comp measurable_fst))).aemeasurable,
    lintegral_prod (fun x : FullState n D N ↦ jointWeight L x * ENNReal.ofReal (x.2.1 j))
      ((measurable_jointWeight L).mul (ENNReal.measurable_ofReal.comp
        (((measurable_pi_apply j).comp measurable_fst).comp measurable_snd))).aemeasurable]
  refine lintegral_congr fun s ↦ ?_
  simp only [jointWeight_eq]
  have e1 : ∀ y : (Fin (n + 1) → ℝ) × (Fin D → Fin (n + 1) → ℝ),
      stateFactor L s * (alphaFactor s y.1 * betaFactor s y.2) *
        ENNReal.ofReal (pooledEstimate lam s j) =
      (stateFactor L s * ENNReal.ofReal (pooledEstimate lam s j)) *
        (alphaFactor s y.1 * betaFactor s y.2) := fun y ↦ by ring
  have e2 : ∀ y : (Fin (n + 1) → ℝ) × (Fin D → Fin (n + 1) → ℝ),
      stateFactor L s * (alphaFactor s y.1 * betaFactor s y.2) * ENNReal.ofReal (y.1 j) =
      stateFactor L s * ((alphaFactor s y.1 * ENNReal.ofReal (y.1 j)) * betaFactor s y.2) :=
    fun y ↦ by ring
  simp only [e1, e2]
  rw [lintegral_const_mul_prod _ (measurable_alphaFactor s) (measurable_betaFactor s),
    lintegral_const_mul_prod (f := fun α ↦ alphaFactor s α * ENNReal.ofReal (α j)) _
      ((measurable_alphaFactor s).mul hα) (measurable_betaFactor s),
    lintegral_alphaFactor_mul hlam]
  ring

/-- **The pooled estimate and `α` have the same integral under the posterior.** For positive
Dirichlet parameters, `α_j` and the Dirichlet posterior mean `pooledEstimate` computed from the
discrete state have the same integral under `msiqPosterior`. When the evidence is positive and
finite, `msiqPosterior` is a probability measure, and the identity says that the posterior mean of
`α_j` is the posterior mean of the pooled estimate. -/
theorem integral_pooledEstimate {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j) (a b : ℝ)
    (L : ReadIndex N → Fin (n + 1) → ℝ≥0∞) (j : Fin (n + 1)) :
    ∫ x, pooledEstimate lam x.1 j ∂msiqPosterior N lam a b L =
      ∫ x, x.2.1 j ∂msiqPosterior N lam a b L := by
  have := isProbabilityMeasure_dirichletMeasure hlam
  have h1 : msiqPosterior N lam a b L ≪ jointMeasure N lam a b L := by
    rw [msiqPosterior]
    exact Measure.smul_absolutelyContinuous
  have h2 : jointMeasure N lam a b L ≪ baseMeasure N lam a b := by
    rw [jointMeasure]
    exact withDensity_absolutelyContinuous _ _
  have hq : QuasiMeasurePreserving (fun x : FullState n D N ↦ x.2.1)
      (baseMeasure N lam a b) (dirichletMeasure lam) := by
    rw [baseMeasure]
    exact Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd
  have hnn : 0 ≤ᵐ[msiqPosterior N lam a b L] fun x ↦ x.2.1 j := by
    filter_upwards [(h1.trans h2).ae_le (QuasiMeasurePreserving.ae hq (ae_mem_probVectors lam))]
      with x hx
    exact hx.1 j
  have hpm := measurable_pooledEstimate (N := N) lam j
  have hαm : Measurable fun x : FullState n D N ↦ x.2.1 j :=
    ((measurable_pi_apply j).comp measurable_fst).comp measurable_snd
  have hL : ∫⁻ x, ENNReal.ofReal (pooledEstimate lam x.1 j) ∂msiqPosterior N lam a b L =
      ∫⁻ x, ENNReal.ofReal (x.2.1 j) ∂msiqPosterior N lam a b L := by
    have hw := measurable_jointWeight (n := n) (D := D) (N := N) L
    have hm1 : Measurable fun x : FullState n D N ↦ ENNReal.ofReal (pooledEstimate lam x.1 j) :=
      ENNReal.measurable_ofReal.comp (hpm.comp measurable_fst)
    have hm2 : Measurable fun x : FullState n D N ↦ ENNReal.ofReal (x.2.1 j) :=
      ENNReal.measurable_ofReal.comp hαm
    rw [msiqPosterior, lintegral_smul_measure, lintegral_smul_measure, jointMeasure,
      lintegral_withDensity_eq_lintegral_mul _ hw hm1,
      lintegral_withDensity_eq_lintegral_mul _ hw hm2]
    congr 1
    exact lintegral_jointWeight_mul_pooledEstimate hlam a b L j
  have hpm' : Measurable fun x : FullState n D N ↦ pooledEstimate lam x.1 j :=
    hpm.comp measurable_fst
  have hnn' : 0 ≤ᵐ[msiqPosterior N lam a b L] fun x : FullState n D N ↦ pooledEstimate lam x.1 j :=
    Eventually.of_forall fun x ↦ (pooledEstimate_pos hlam x.1 j).le
  rw [integral_eq_lintegral_of_nonneg_ae hnn' hpm'.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hnn hαm.aestronglyMeasurable, hL]

/-- **Ergodic averages of the MSIQ estimate.** Let the Dirichlet parameters be positive, and let
`P` be a probability measure on paths of states for which the left shift is ergodic and whose
initial state has the law of `(γ, E, Z)` under the MSIQ posterior. Then for every `burn`, almost
surely, for every isoform `j`, the averages of the pooled estimates after `burn` converge to the
posterior mean of `α_j`. No Gibbs structure of the path is needed beyond these two
hypotheses. -/
theorem iterationAverage_tendsto_of_ergodic {lam : Fin (n + 1) → ℝ} (hlam : ∀ j, 0 < lam j)
    (a b : ℝ) (L : ReadIndex N → Fin (n + 1) → ℝ≥0∞)
    (P : Measure (ℕ → State n D N)) [IsProbabilityMeasure P]
    (h_initial : P.map (fun p ↦ p 0) = (msiqPosterior N lam a b L).map Prod.fst)
    (h_ergodic : Ergodic (fun p : ℕ → State n D N ↦ fun t ↦ p (t + 1)) P) (burn : ℕ) :
    ∀ᵐ p ∂P, ∀ j : Fin (n + 1),
      Tendsto (fun T ↦ iterationAverage lam p burn T j) atTop
        (𝓝 (∫ x, x.2.1 j ∂msiqPosterior N lam a b L)) := by
  rw [ae_all_iff]
  intro j
  have hpm := measurable_pooledEstimate (N := N) lam j
  have hbound : ∀ s : State n D N, |pooledEstimate lam s j| ≤ 1 := fun s ↦
    abs_le.mpr ⟨by linarith [pooledEstimate_pos hlam s j], pooledEstimate_le_one hlam s j⟩
  filter_upwards [tendsto_average_of_ergodic P h_ergodic hpm hbound burn] with p hp
  have hlim : ∫ s, pooledEstimate lam s j ∂P.map (fun p ↦ p 0) =
      ∫ x, x.2.1 j ∂msiqPosterior N lam a b L := by
    rw [h_initial, integral_map measurable_fst.aemeasurable hpm.aestronglyMeasurable,
      integral_pooledEstimate hlam]
  rw [hlim] at hp
  exact hp

end Posterior

set_option linter.unusedVariables false in
/-- The average MSIQ estimate converges almost surely to the posterior mean of `α`
as the number of Gibbs sweeps grows, after omitting any fixed number of initial sweeps.
There are `D > 0` samples, finitely many reads, and `J = n + 1 > 0` isoforms.
Positive Beta and Dirichlet parameters, finite read likelihoods, and positive finite evidence
make conditioning valid. Zero read likelihoods are allowed.

The collapsed law `pi` integrates out `α` and `β` from the specified hierarchical posterior.
Its sweep `gibbsSweep pi` resamples each coordinate from its full conditional under `pi`.
`h_gibbs` specifies the conditional law of the next sweep given the entire finite history, rather
than only adjacent marginals.
`h_initial` and `h_ergodic` explicitly assume a stationary, ergodic Gibbs path; these are
sufficient Monte Carlo hypotheses, not a claim that finite burn-in guarantees stationarity.
This concerns increasing iteration count, with the observed reads held fixed.

Source: W. V. Li, A. Zhao, S. Zhang and J. J. Li, "MSIQ: Joint Modeling of Multiple RNA-seq
Samples for Accurate Isoform Quantification" (2016), Section 2, Lemma 2.1,
https://doi.org/10.48550/arXiv.1603.05915. -/
public theorem iterationAverage_tendsto_posterior_mean
    (n D : ℕ) (hD : 0 < D) (N : Fin D → ℕ)
    (lam : Fin (n + 1) → ℝ) (hlam : ∀ j, 0 < lam j)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (L : ReadIndex N → Fin (n + 1) → ℝ≥0∞) (hL : ∀ r j, L r j ≠ ⊤)
    (h_evidence : jointMeasure N lam a b L Set.univ ≠ 0)
    (h_finite : jointMeasure N lam a b L Set.univ ≠ ⊤)
    (pi : Measure (State n D N)) [IsProbabilityMeasure pi]
    (h_collapsed : pi = (msiqPosterior N lam a b L).map Prod.fst)
    (K : Kernel (State n D N) (State n D N)) [IsMarkovKernel K]
    (h_sweep : K = gibbsSweep pi)
    (P : Measure (ℕ → State n D N)) [IsProbabilityMeasure P]
    (h_initial : P.map (fun p ↦ p 0) = pi)
    (h_gibbs : ∀ t : ℕ,
      P.map (fun p ↦ ((fun i : Fin (t + 1) ↦ p i), p (t + 1))) =
        (P.map (fun p ↦ fun i : Fin (t + 1) ↦ p i)) ⊗ₘ
          K.comap (fun q ↦ q (Fin.last t)) (measurable_pi_apply _))
    (h_ergodic : Ergodic (fun p : ℕ → State n D N ↦ fun t ↦ p (t + 1)) P)
    (burn : ℕ) :
    ∀ᵐ p ∂P, ∀ j : Fin (n + 1),
      Filter.Tendsto (fun T ↦ iterationAverage lam p burn T j) Filter.atTop
        (nhds (∫ x, x.2.1 j ∂msiqPosterior N lam a b L)) :=
  -- Ergodicity of the shift and the law of the first state are enough.
  iterationAverage_tendsto_of_ergodic hlam a b L P (h_initial.trans h_collapsed) h_ergodic burn

end WantedExt.Biology.ConsistentGroupIsoformWanted
