/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Generative.FittingCriteria

/-!
# Tests for generative and discriminative fits

On one input with a false label, a fair coin and a deterministic false label have the same
strict half-threshold prediction but different likelihoods. The affine tests use both cubes in
one dimension and check the boundary decision, the intercept and the distinction between losses.
-/

namespace Cslib.MachineLearning.FittingCriteriaTests

open AffineClassification MeasureTheory PACLearning ProbabilityTheory
open scoped Classical ENNReal

-- `true` indexes a fair coin; `false` gives the label false with certainty.
private noncomputable def coins : NormalizedDensityFamily (Unit × Bool) Bool Measure.count where
  dens b z := if b then 2⁻¹ else if z.2 then 0 else 1
  measurable _ := (measurable_of_countable _).aemeasurable
  normalized b := by
    cases b <;> simp [lintegral_count, tsum_fintype, Fintype.sum_prod_type]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private noncomputable def labels (b : Bool) : Kernel Unit Bool :=
  Kernel.const Unit (coins.law b).snd

private theorem label_mass (b y : Bool) : labels b () {y} = coins.dens b ((), y) := by
  have h : Prod.snd ⁻¹' {y} = ({((), y)} : Set (Unit × Bool)) := by ext z; simp [Prod.ext_iff]
  rw [labels, Kernel.const_apply, Measure.snd_apply (measurableSet_singleton _), h,
    NormalizedDensityFamily.law, withDensity_apply _ (measurableSet_singleton _),
    lintegral_singleton, Measure.count_singleton, mul_one]

private theorem conditional (b : Bool) :
    IsMarkovKernel (labels b) ∧ (coins.law b).IsCondKernel (labels b) := by
  have := coins.isProbabilityMeasure_law b
  refine ⟨by unfold labels; infer_instance, ⟨?_⟩⟩
  rw [labels, Measure.compProd_const]
  apply Measure.ext_of_singleton
  rintro ⟨⟨⟩, y⟩
  have h : Prod.snd ⁻¹' {y} = ({((), y)} : Set (Unit × Bool)) := by ext z; simp [Prod.ext_iff]
  rw [← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.snd_apply (measurableSet_singleton _), h, Set.singleton_prod_singleton,
    show ({()} : Set Unit) = Set.univ by ext; simp,
    measure_univ, one_mul]

-- Both likelihoods choose the deterministic model. The fair coin fits only by error count.
example : IsGenerativeDiscriminativePair coins labels (fun _ => 1 / 2)
    (fun A => decide (true ∈ A)) (fun _ : Fin 1 => ((), false)) false true := by
  refine ⟨inferInstance, conditional, isMaxOn_univ_iff.mpr ?_, Or.inr (isMinOn_univ_iff.mpr ?_)⟩
  · intro b
    cases b <;> simp [coins]
  · intro b
    have hhalf : ¬ (2⁻¹ : ℝ) < (labels true () {true}).toReal := by
      rw [label_mass]
      norm_num [coins, ENNReal.toReal_inv]
    simp [empiricalMiscount, hhalf]

example : ¬ IsMaxOn (fun b => labels b () {false}) Set.univ true := by
  intro h
  have hle := isMaxOn_univ_iff.mp h false
  rw [label_mass, label_mass] at hle
  exact (ENNReal.inv_lt_one.mpr (by norm_num : (1 : ℝ≥0∞) < 2)).not_ge hle

-- With both labels at the same input, the deterministic coin assigns zero likelihood.
example : IsGenerativeDiscriminativePair coins labels (fun _ => 1 / 2)
    (fun A => decide (true ∈ A)) ![((), false), ((), true)] true true := by
  refine ⟨inferInstance, conditional, isMaxOn_univ_iff.mpr ?_, Or.inl (isMaxOn_univ_iff.mpr ?_)⟩
  · intro b
    cases b <;> simp [Fin.prod_univ_two, coins]
  · intro b
    cases b <;> simp [Fin.prod_univ_two, label_mass, coins]

-- An empty sample is allowed for joint likelihood, unlike empirical risk.
example : IsMaxOn (fun p => (NaiveBayes.Params.bernoulliJointFamily 1).iidLikelihood 0 p
    (fun i => Fin.elim0 i)) Set.univ
    (NaiveBayes.Params.mle (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i)) :=
  NaiveBayes.Params.isMaxOn_bernoulliJointFamily (n := 1) (fun i : Fin 0 => Fin.elim0 i)

private def vertex : cube true 1 := ⟨0, fun _ => Or.inl rfl⟩

private noncomputable def midpoint : cube false 1 :=
  ⟨WithLp.toLp 2 (fun _ => 1 / 2), by norm_num [cube, unitInterval]⟩

example : binaryBayesClassifier (logisticProb ![1, -2]) vertex = true := by
  rw [threshold_logisticProb]
  norm_num [vertex]

example : binaryBayesClassifier (logisticProb ![1, -2]) midpoint = false := by
  rw [threshold_logisticProb, EuclideanSpace.inner_eq_star_dotProduct]
  change decide (0 < ((fun _ : Fin 1 => (1 : ℝ) / 2) ⬝ᵥ star ![-2]) + 1) = false
  norm_num [dotProduct]

example : IsDiscriminativeFit (fun _ : Fin 1 => (vertex, false))
    (binaryBayesClassifier (logisticProb 0)) :=
  (zero_fit_not_logisticMin vertex).1

end Cslib.MachineLearning.FittingCriteriaTests
