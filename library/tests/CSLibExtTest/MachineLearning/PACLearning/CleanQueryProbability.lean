/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PACLearning.CleanQueryProbability
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for recovery of a clean query probability -/

namespace Cslib.MachineLearning.PACLearning

open MeasureTheory ProbabilityTheory

-- With no flips, the query on the sampled input has its clean probability under the input law.
example {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Measure X} [IsProbabilityMeasure D]
    {x : Ω → X} {f : X → Bool} {χ : X × Bool → Bool}
    (hx : MeasurePreserving x μ D) (hf : Measurable f) (hχ : Measurable χ) :
    D.real {z | χ (z, f z) = true} = μ.real {ω | χ (x ω, f (x ω)) = true} := by
  simpa using (recover_clean_query_probability (η := 0) hx hf hχ measurable_const
    (indepFun_const_right x false) (by simp) (by norm_num [Set.mem_Ico])).2

-- The clean label is false. The test accepts both labels on true inputs and only the true
-- label on false inputs, so both correction probabilities are 1/2. The flip rate is 1/4.
example :
    let D := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
    let ν := bernoulliMeasure true false ⟨1 / 4, by constructor <;> norm_num⟩
    (D.prod ν).real {ω | (ω.1 || ω.2) = true} = 5 / 8 := by
  intro D ν
  have hD : D.real {true} = 1 / 2 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp)
  have hD' : D.real {false} = 1 - 1 / 2 :=
    bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) rfl
  have hflip : (D.prod ν).real (Prod.snd ⁻¹' {true}) = 1 / 4 := by
    rw [measurePreserving_snd.measureReal_preimage (measurableSet_singleton true).nullMeasurableSet]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp)
  have h := (recover_clean_query_probability (f := fun _ => false) (χ := fun z => z.1 || z.2)
    measurePreserving_fst measurable_const (measurable_of_finite _) measurable_snd
    (indepFun_prod measurable_id measurable_id) hflip (by norm_num [Set.mem_Ico])).2
  have ha : {z : Bool | (z || false) ≠ (z || true)} = {false} := by
    ext z; cases z <;> simp
  have hb : {z : Bool | (z || false) = true ∧ (z || true) = true} = {true} := by simp
  dsimp only at h
  rw [ha, hb, hD', hD] at h
  simp [hD] at h ⊢
  rw [eq_div_iff (by norm_num)] at h
  linarith

end Cslib.MachineLearning.PACLearning
