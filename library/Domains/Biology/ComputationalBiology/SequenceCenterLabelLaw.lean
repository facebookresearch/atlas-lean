/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SequenceCenterPosteriorDensity

/-!
# Conditional labels for a sequence-center mixture

Tagging a parameter with its conditional labels preserves both the count and the parameter law.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.SequenceCenterGaussianMixtureWanted.Sampler

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.ComputationalBiology.SequenceCenterGaussianMixture
open scoped ENNReal NNReal

variable {X : Type*} {N : ℕ} {L U : ℝ} (D : X → X → ℝ) (x : Fin N → X)

lemma measurable_parameters : Measurable (parameters (N := N)) := by
  refine measurable_slices fun n => ?_
  have hi : Measurable (Sigma.mk (β := Param N) n) :=
    fun _ hA => MeasurableSpace.measurableSet_iInf.mp hA n
  exact hi.comp measurable_fst

private def labelLaw (s : State N) : Measure (SamplerState N) :=
  (conditionalLabels D x s).map fun z => ⟨s.1, s.2, z⟩

private lemma label_measurable : Measurable (labelLaw D x) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => measurable_slices fun n => ?_
  let tag := fun (θ : Param N n) (z : Fin N → Fin (n + 1)) =>
    (⟨n, θ, z⟩ : SamplerState N)
  let f := fun (θ : Param N n) (z : Fin N → Fin (n + 1)) =>
    ENNReal.ofReal (labelProb θ z * condLikelihood D x θ z / likelihood D x θ)
  have he (θ : Param N n) : labelLaw D x ⟨n, θ⟩ A =
      ∑ z, {p | tag p z ∈ A}.indicator (fun p => f p z) θ := by
    change ((Measure.count.withDensity (f θ)).map (tag θ)) A = _
    have ht := measurable_of_countable (tag θ)
    rw [Measure.map_apply ht hA, withDensity_apply _ (ht hA), ← lintegral_indicator (ht hA),
      lintegral_count, tsum_fintype]
    exact Finset.sum_congr rfl fun z _ => by unfold Set.indicator; rfl
  simp_rw [he]
  refine Finset.measurable_sum _ fun z _ => Measurable.indicator ?_ ?_
  · refine Measurable.ennreal_ofReal (Measurable.div (Measurable.mul ?_ ?_)
      (measurable_likelihood D x n))
    · unfold labelProb
      fun_prop
    · unfold condLikelihood
      refine Finset.measurable_prod _ fun i _ => (measurable_kernel D x i).comp
        (show Measurable (fun θ : Param N n => (θ.2.1 (z i), θ.2.2 (z i))) by fun_prop)
  · exact (measurable_id.prodMk (measurable_const (a := z)))
      (MeasurableSpace.measurableSet_iInf.mp hA n)

private lemma conditional_prob (hL : 0 < L) {s : State N} (hs : Valid L U s) :
    IsProbabilityMeasure (conditionalLabels D x s) := by
  have hv (j) : 0 < s.2.2.1 j := hL.trans_le (hs.2.2.1 j).1
  have hlik : 0 < likelihood D x s.2 := Finset.prod_pos fun i _ =>
    marginal_joint_pos D x (fun j => (hs.1 j).le) hs.2.1 hv (x i)
  constructor
  rw [conditionalLabels, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg, ← Finset.sum_div,
    sum_labelProb_mul_condLikelihood, div_self hlik.ne', ENNReal.ofReal_one]
  exact fun z _ => (div_pos (mul_pos (Finset.prod_pos fun i _ => hs.1 (z i))
    (Finset.prod_pos fun i _ => kernel_pos D (hv (z i)) _ _)) hlik).le

private lemma label_marginal (hL : 0 < L) {s : State N} (hs : Valid L U s) :
    (labelLaw D x s).map parameters = Measure.dirac s := by
  have := conditional_prob D x hL hs
  unfold labelLaw
  rw [Measure.map_map measurable_parameters (measurable_of_countable _)]
  change (conditionalLabels D x s).map (fun _ => s) = _
  rw [Measure.map_const, measure_univ, one_smul]

lemma augment (hL : 0 < L) {r : ℝ≥0} {γ α β : ℝ} {π : Fin N → ℝ}
    {μ : Fin N → Measure (State N)} (hp : ∀ i, 0 < π i) (hs : ∑ i, π i = 1)
    (hj : jointPosterior r D x γ α β L U = mix π μ) (hm : ∀ i, IsProbabilityMeasure (μ i))
    (hv : ∀ i, ∀ᵐ s ∂μ i, Valid L U s ∧ s.1 = i.val) :
    IsProbabilityMeasure (jointPosterior r D x γ α β L U) ∧
    IsProbabilityMeasure (augmentedPosterior r D x γ α β L U) ∧
    (augmentedPosterior r D x γ α β L U).map parameters = jointPosterior r D x γ α β L U ∧
    ∃ ρ : Fin N → Measure (SamplerState N), augmentedPosterior r D x γ α β L U = mix π ρ ∧
      (∀ i, IsProbabilityMeasure (ρ i)) ∧
      ∀ i, ∀ᵐ s ∂ρ i, Valid L U (parameters s) ∧ s.1 = i.val := by
  let ρ := fun i => (μ i).bind (labelLaw D x)
  have hme := label_measurable D x
  have hmap (i) : (ρ i).map parameters = μ i := by
    unfold ρ
    rw [Measure.map_bind hme.aemeasurable measurable_parameters.aemeasurable]
    refine (Measure.bind_congr_right ?_).trans Measure.bind_dirac
    exact (hv i).mono fun s h => label_marginal D x hL h.1
  have hm' (i) : IsProbabilityMeasure (ρ i) := by
    rw [← Measure.isProbabilityMeasure_map_iff measurable_parameters.aemeasurable, hmap]
    exact hm i
  have he : augmentedPosterior r D x γ α β L U = mix π ρ := by
    change (jointPosterior r D x γ α β L U).bind (labelLaw D x) = _
    rw [hj, mix, Measure.bind_sum _ _ hme.aemeasurable]
    simp_rw [Measure.bind_smul _ _ hme.aemeasurable]
    rfl
  have hp' : ∀ i, 0 ≤ π i := fun i => (hp i).le
  refine ⟨hj.symm ▸ mix_prob hp' hs hm, he.symm ▸ mix_prob hp' hs hm', ?_, ρ, he, hm', ?_⟩
  · rw [he, hj]
    ext A hA
    rw [Measure.map_apply measurable_parameters hA, mix_apply, mix_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Measure.map_apply measurable_parameters hA, hmap]
  · intro i
    apply ae_of_ae_map (p := fun s => Valid L U s ∧ s.1 = i.val) measurable_parameters.aemeasurable
    rw [hmap]
    exact hv i

end WantedExt.Biology.SequenceCenterGaussianMixtureWanted.Sampler
