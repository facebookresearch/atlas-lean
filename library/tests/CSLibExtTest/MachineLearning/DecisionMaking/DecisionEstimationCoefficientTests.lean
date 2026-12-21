/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.DecisionMaking.DecisionEstimationCoefficient
import CSLibExtTest.MachineLearning.DecisionMaking.StructuredObservations

/-!
# Tests for `CSLibExt.MachineLearning.DecisionMaking.DecisionEstimationCoefficient`

The two-armed Bernoulli bandit `M` with success probabilities `1/4` and `3/4` of the tests of
`CSLibExt.MachineLearning.DecisionMaking.StructuredObservations`, a model with no observations,
has bounded means and the optimal arm `1`.

* It is a mixture of models in the class it forms alone, and every such mixture has its laws.
* Relative to itself, the class it forms alone has decision-estimation coefficient `0` at every
  scale: playing arm `1` costs nothing, and no distribution over arms has negative payoff. So does
  the class itself, the supremum over its mixtures.
* Relative to any reference model, that coefficient is the smaller of the payoffs of the two arms.
  Relative to the model that pays reward `0` at both arms, it is negative at every scale `γ > 0`:
  playing arm `1` pays `-2γ` times the squared Hellinger distance between the laws at arm `1`,
  which differ.
* The payoff is integrable against every finite measure on the two arms.
-/

namespace CSLibExtTest.MachineLearning.DecisionMaking.DecisionEstimationCoefficient

open MeasureTheory ProbabilityTheory Cslib.MachineLearning Cslib.MachineLearning.DecisionMaking
open MathlibExt.Probability.HellingerDistance
open MathlibExt.Probability.TotalVariationDistance
open CSLibExtTest.MachineLearning.DecisionMaking.StructuredObservations
open scoped NNReal ENNReal

-- The model is a mixture of models in the class it forms alone.
theorem mem_mixtures : M ∈ mixtures ({M} : Set (Model (Fin 2) Unit)) :=
  ⟨1, fun _ => 1, fun _ => M, fun _ => rfl, by simp, fun π => by simp⟩

-- Every mixture of models in that class has the laws of the model.
theorem kernel_eq_of_mem_mixtures {M' : Model (Fin 2) Unit}
    (hM' : M' ∈ mixtures ({M} : Set (Model (Fin 2) Unit))) (π : Fin 2) :
    M'.kernel π = M.kernel π := by
  obtain ⟨n, w, Ms, hMs, hw, hk⟩ := hM'
  have hMs' : ∀ i, Ms i = M := fun i => hMs i
  have hw' : ∑ i, (w i : ℝ≥0∞) = 1 := by
    rw [← ENNReal.ofNNReal_finsetSum, hw, ENNReal.coe_one]
  rw [hk π]
  simp only [hMs']
  rw [← Finset.sum_smul, hw', one_smul]

-- Relative to a reference model with the same laws, the payoff is the regret of the decision.
theorem decRef_eq_zero_of_kernel_eq (γ : ℝ) {M' : Model (Fin 2) Unit}
    (hk : ∀ π, M'.kernel π = M.kernel π) :
    decRef γ ({M} : Set (Model (Fin 2) Unit)) M' = 0 := by
  have hbdd : BddAbove (Set.range M.meanReward) :=
    ⟨1, Set.forall_mem_range.2 fun π => (hasBoundedMeans_M π).2.2⟩
  have hsup : (⨆ π, M.meanReward π) = M.meanReward 1 :=
    M.iSup_meanReward_eq isOptimalDecision_one
  have hinner : ∀ p : ProbabilityMeasure (Fin 2),
      (⨆ M'' : ({M} : Set (Model (Fin 2) Unit)),
        ∫ π, ((⨆ π', (M'' : Model (Fin 2) Unit).meanReward π') -
          (M'' : Model (Fin 2) Unit).meanReward π -
          γ * (2 * hellingerDist ((M'' : Model (Fin 2) Unit).kernel π) (M'.kernel π) ^ 2))
          ∂(p : Measure (Fin 2))) =
      ∫ π, ((⨆ π', M.meanReward π') - M.meanReward π) ∂(p : Measure (Fin 2)) := by
    intro p
    rw [ciSup_unique]
    refine integral_congr_ae (Filter.Eventually.of_forall fun π => ?_)
    change (⨆ π', M.meanReward π') - M.meanReward π -
      γ * (2 * hellingerDist (M.kernel π) (M'.kernel π) ^ 2) = _
    rw [hk π, hellingerDist_self]
    ring
  have hnonneg : ∀ p : ProbabilityMeasure (Fin 2),
      0 ≤ ∫ π, ((⨆ π', M.meanReward π') - M.meanReward π) ∂(p : Measure (Fin 2)) :=
    fun p => integral_nonneg fun π => sub_nonneg.2 (le_ciSup hbdd π)
  let p₀ : ProbabilityMeasure (Fin 2) := ⟨Measure.dirac 1, inferInstance⟩
  have hp₀ : ∫ π, ((⨆ π', M.meanReward π') - M.meanReward π) ∂(p₀ : Measure (Fin 2)) = 0 := by
    change ∫ π, ((⨆ π', M.meanReward π') - M.meanReward π) ∂(Measure.dirac (1 : Fin 2)) = 0
    rw [integral_dirac, hsup, sub_self]
  unfold decRef
  simp_rw [hinner]
  exact le_antisymm ((ciInf_le ⟨0, Set.forall_mem_range.2 hnonneg⟩ p₀).trans hp₀.le)
    (le_ciInf hnonneg)

-- Relative to itself, the class the model forms alone has coefficient `0` at every scale.
example (γ : ℝ) : decRef γ ({M} : Set (Model (Fin 2) Unit)) M = 0 :=
  decRef_eq_zero_of_kernel_eq γ fun _ => rfl

-- So does the class itself: every mixture of its models has the model's laws.
example (γ : ℝ) : dec γ ({M} : Set (Model (Fin 2) Unit)) = 0 := by
  have : Nonempty (mixtures ({M} : Set (Model (Fin 2) Unit))) := ⟨⟨M, mem_mixtures⟩⟩
  unfold dec
  simp_rw [fun M' : mixtures ({M} : Set (Model (Fin 2) Unit)) =>
    decRef_eq_zero_of_kernel_eq γ (kernel_eq_of_mem_mixtures M'.2)]
  exact ciSup_const

/-- For the class `{M}`, the payoff of a decision relative to a reference model `M'` at
scale `γ`. -/
noncomputable def payoff (γ : ℝ) (M' : Model (Fin 2) Unit) (π : Fin 2) : ℝ :=
  (⨆ π', M.meanReward π') - M.meanReward π -
    γ * (2 * hellingerDist (M.kernel π) (M'.kernel π) ^ 2)

-- Relative to any reference model, the coefficient of the class `{M}` is the smaller payoff of the
-- two arms: a point mass pays the payoff of its arm, and every distribution pays at least the
-- smaller one.
theorem decRef_eq_min (γ : ℝ) (M' : Model (Fin 2) Unit) :
    decRef γ ({M} : Set (Model (Fin 2) Unit)) M' = min (payoff γ M' 0) (payoff γ M' 1) := by
  have hinner : ∀ p : ProbabilityMeasure (Fin 2),
      (⨆ M'' : ({M} : Set (Model (Fin 2) Unit)),
        ∫ π, ((⨆ π', (M'' : Model (Fin 2) Unit).meanReward π') -
          (M'' : Model (Fin 2) Unit).meanReward π -
          γ * (2 * hellingerDist ((M'' : Model (Fin 2) Unit).kernel π) (M'.kernel π) ^ 2))
          ∂(p : Measure (Fin 2))) = ∫ π, payoff γ M' π ∂(p : Measure (Fin 2)) := by
    intro p
    rw [ciSup_unique]
    rfl
  have hlow : ∀ p : ProbabilityMeasure (Fin 2),
      min (payoff γ M' 0) (payoff γ M' 1) ≤ ∫ π, payoff γ M' π ∂(p : Measure (Fin 2)) := by
    intro p
    have hint : Integrable (payoff γ M') (p : Measure (Fin 2)) :=
      integrable_payoff hasBoundedMeans_M M' γ _
    have hpt : ∀ π, min (payoff γ M' 0) (payoff γ M' 1) ≤ payoff γ M' π := by
      intro π
      fin_cases π
      · exact min_le_left _ _
      · exact min_le_right _ _
    calc min (payoff γ M' 0) (payoff γ M' 1)
        = ∫ _π, min (payoff γ M' 0) (payoff γ M' 1) ∂(p : Measure (Fin 2)) := by simp
      _ ≤ ∫ π, payoff γ M' π ∂(p : Measure (Fin 2)) :=
          integral_mono (integrable_const _) hint hpt
  have hdirac : ∀ a : Fin 2,
      ∫ π, payoff γ M' π ∂((⟨Measure.dirac a, inferInstance⟩ : ProbabilityMeasure (Fin 2)) :
        Measure (Fin 2)) = payoff γ M' a := fun a => by
    change ∫ π, payoff γ M' π ∂(Measure.dirac a) = _
    rw [integral_dirac]
  have hbdd : BddBelow (Set.range fun p : ProbabilityMeasure (Fin 2) =>
      ∫ π, payoff γ M' π ∂(p : Measure (Fin 2))) :=
    ⟨min (payoff γ M' 0) (payoff γ M' 1), Set.forall_mem_range.2 hlow⟩
  unfold decRef
  simp_rw [hinner]
  refine le_antisymm (le_min ?_ ?_) (le_ciInf hlow)
  · exact (ciInf_le hbdd ⟨Measure.dirac 0, inferInstance⟩).trans (hdirac 0).le
  · exact (ciInf_le hbdd ⟨Measure.dirac 1, inferInstance⟩).trans (hdirac 1).le

/-- The reference model that pays reward `0` at both arms. -/
noncomputable def zeroModel : Model (Fin 2) Unit where
  kernel := Kernel.const _ (Measure.dirac (0, ()))
  isMarkovKernel_kernel := inferInstance

-- Its laws differ from those of `M` at arm `1`, where the mean rewards are `0` and `3/4`.
theorem kernel_one_ne_zeroModel : M.kernel 1 ≠ zeroModel.kernel 1 := by
  intro h
  have h1 : M.meanReward 1 = zeroModel.meanReward 1 := by
    simp only [Model.meanReward, h]
  have h2 : zeroModel.meanReward 1 = 0 := by
    simp [Model.meanReward, zeroModel]
  rw [h2, meanReward_M] at h1
  norm_num [q] at h1

-- At a scale `γ > 0`, the class `{M}` has a negative coefficient relative to `zeroModel`: playing
-- arm `1` pays `-2γ d_Hell(M(1), zeroModel(1))²`, and that Hellinger distance is positive.
theorem decRef_zeroModel_lt_zero {γ : ℝ} (hγ : 0 < γ) :
    decRef γ ({M} : Set (Model (Fin 2) Unit)) zeroModel < 0 := by
  rw [decRef_eq_min]
  refine (min_le_right _ _).trans_lt ?_
  have hsup : (⨆ π, M.meanReward π) = M.meanReward 1 :=
    M.iSup_meanReward_eq isOptimalDecision_one
  have htv : 0 < totalVariationDist (M.kernel 1) (zeroModel.kernel 1) :=
    lt_of_le_of_ne totalVariationDist_nonneg
      (fun h => kernel_one_ne_zeroModel (totalVariationDist_eq_zero_iff.mp h.symm))
  have hH : 0 < hellingerDist (M.kernel 1) (zeroModel.kernel 1) :=
    lt_of_lt_of_le (div_pos htv (Real.sqrt_pos.mpr two_pos))
      (totalVariationDist_div_sqrt_two_le_hellingerDist _ _)
  simp only [payoff, hsup, sub_self, zero_sub, neg_lt_zero]
  positivity

-- The payoff is integrable against every finite measure on the two arms.
example (M' : Model (Fin 2) Unit) (γ : ℝ) (p : Measure (Fin 2)) [IsFiniteMeasure p] :
    Integrable (fun π => (⨆ π', M.meanReward π') - M.meanReward π -
      γ * (2 * hellingerDist (M.kernel π) (M'.kernel π) ^ 2)) p :=
  integrable_payoff hasBoundedMeans_M M' γ p

end CSLibExtTest.MachineLearning.DecisionMaking.DecisionEstimationCoefficient
