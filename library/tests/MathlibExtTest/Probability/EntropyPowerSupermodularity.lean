/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EntropyPowerSupermodularity
import MathlibExt.Probability.Geometry.UniformInterval

/-!
# Tests for the entropy-power counterexample

Check the refutation and the zero entropy of the uniform law on an interval of length one.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.EntropyPowerSupermodularityAIMConvexGeometryProblem25Wanted
open MathlibExt.Probability.ThinShell
open scoped ENNReal

example : ¬ entropyPowerSupermodular := entropyPowerSupermodular_refuted

-- A uniform law on an interval of length one has finite entropy, equal to zero.
example : HasFiniteEntropyDensity (uniformInterval (1 / 2)) id ∧
    entropy (uniformInterval (1 / 2)) id = 0 := by
  let S := symmetricInterval (1 / 2)
  have hS : MeasurableSet S :=
    measurableSet_Icc.preimage lineIsometry.symm.continuous.measurable
  have hv : volume S = 1 := by rw [symmetricInterval_volume]; norm_num
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := S.indicator fun _ => 1
  have hm : Measurable (fun x => ENNReal.ofReal (f x)) :=
    (measurable_const.indicator hS).ennreal_ofReal
  have hmap : (uniformInterval (1 / 2)).map id =
      volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
    rw [Measure.map_id]
    change ProbabilityTheory.cond volume S = _
    rw [cond_eq_withDensity_indicator volume hS (by simp [hv])]
    simp only [hv, inv_one, ENNReal.toReal_one, f]
  have : IsProbabilityMeasure (uniformInterval (1 / 2)) :=
    uniformInterval_probability (by norm_num)
  have : HasPDF id (uniformInterval (1 / 2)) volume :=
    hasPDF_of_map_eq_withDensity aemeasurable_id _ hm.aemeasurable hmap
  have hd := (pdf.eq_of_map_eq_withDensity' (X := id) _ hm.aemeasurable).1 hmap
  have hz : (fun x => (pdf id (uniformInterval (1 / 2)) volume x).toReal *
      Real.log (pdf id (uniformInterval (1 / 2)) volume x).toReal) =ᵐ[volume]
      fun _ => (0 : ℝ) := by
    filter_upwards [hd] with x hx
    rw [hx]
    by_cases h : x ∈ S <;> simp [f, h]
  refine ⟨⟨inferInstance, (integrable_zero _ _ _).congr hz.symm⟩, ?_⟩
  unfold entropy MathlibExt.Probability.IsotropicConstant.differentialEntropy
  rw [integral_congr_ae hz]; simp
