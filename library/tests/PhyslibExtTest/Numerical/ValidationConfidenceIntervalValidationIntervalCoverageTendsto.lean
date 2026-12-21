/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Numerical.ValidationConfidenceIntervalValidationIntervalCoverageTendsto
import Mathlib.Probability.Independence.InfinitePi

/-!
# Tests for asymptotic validation-interval coverage

The examples specialize the coverage limit to an infinite sequence of independent normal
measurements with mean two and variance four. They use two different model predictions and
confidence levels, and also test the equivalent coverage event for the population mean.
-/

open Filter MeasureTheory ProbabilityTheory
open PhyslibExt.ValidationConfidenceInterval
open MathlibExt.Probability.ContinuousDistributions
open scoped Topology

namespace PhyslibExtTest.ValidationConfidenceInterval

private noncomputable def normalSamples : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 2 4)

private instance : IsProbabilityMeasure normalSamples := by
  unfold normalSamples
  infer_instance

private lemma normalSamples_law (i : ℕ) :
    HasLaw (fun ω : ℕ → ℝ => ω i) (gaussianReal 2 4) normalSamples :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 2 4) i).hasLaw

private lemma normalSamples_coverage (model : ℝ) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => normalSamples.real {ω | model - 2 ∈
      validationInterval model (fun i : Fin n => ω i)
        (cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2))}) atTop (𝓝 (1 - α)) := by
  have hIdent : ∀ i, IdentDistrib (fun ω : ℕ → ℝ => ω i) (fun ω => ω 0)
      normalSamples normalSamples := fun i =>
    ⟨(normalSamples_law i).aemeasurable, (normalSamples_law 0).aemeasurable,
      (normalSamples_law i).map_eq.trans (normalSamples_law 0).map_eq.symm⟩
  have hIndep : iIndepFun (fun i (ω : ℕ → ℝ) => ω i) normalSamples :=
    iIndepFun_infinitePi (fun _ => measurable_id)
  have hSq : MemLp (fun ω : ℕ → ℝ => ω 0) 2 normalSamples :=
    (normalSamples_law 0).memLp (memLp_id_gaussianReal' 2 (by simp))
  have hVar : 0 < variance (fun ω : ℕ → ℝ => ω 0) normalSamples := by
    rw [(normalSamples_law 0).variance_eq, variance_id_gaussianReal]
    norm_num
  have hmean : (∫ ω, ω 0 ∂normalSamples) = 2 := by
    rw [(normalSamples_law 0).integral_eq, integral_id_gaussianReal]
  simpa only [hmean] using validationInterval_coverage_tendsto model
    (fun i (ω : ℕ → ℝ) => ω i) hIndep hIdent hSq hVar hα

example :
    Tendsto (fun n : ℕ => normalSamples.real {ω | (3 : ℝ) - 2 ∈
      validationInterval 3 (fun i : Fin n => ω i)
        (cdfQuantile (studentTMeasure (n - 1)) (1 - (1 / 2 : ℝ) / 2))}) atTop
      (𝓝 (1 / 2 : ℝ)) := by
  convert normalSamples_coverage 3 (α := 1 / 2) ⟨by norm_num, by norm_num⟩ using 1; norm_num

example :
    Tendsto (fun n : ℕ => normalSamples.real {ω | (-2 : ℝ) - 2 ∈
      validationInterval (-2) (fun i : Fin n => ω i)
        (cdfQuantile (studentTMeasure (n - 1)) (1 - (1 / 4 : ℝ) / 2))}) atTop
      (𝓝 (3 / 4 : ℝ)) := by
  convert normalSamples_coverage (-2) (α := 1 / 4) ⟨by norm_num, by norm_num⟩ using 1; norm_num

example {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => normalSamples.real {ω | (2 : ℝ) ∈
      studentTInterval (fun i (z : ℕ → ℝ) => z i) n
        (cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2)) ω}) atTop
      (𝓝 (1 - α)) := by
  refine (normalSamples_coverage 5 hα).congr fun n => ?_
  congr 1
  ext ω
  exact sub_mem_validationInterval_iff 5 (fun i (z : ℕ → ℝ) => z i) n ω _ 2

end PhyslibExtTest.ValidationConfidenceInterval
