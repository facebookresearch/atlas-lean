/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BrownianStrongMarkov
import MathlibExt.Probability.Distributions.GaussianTail
import Mathlib.Tactic

/-! # A possibly infinite, continuously valued Brownian stopping time -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory

namespace MathlibExtTest.Probability.BrownianStrongMarkov

variable {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

-- Look at time one. For a positive observation, wait that much longer; otherwise never stop.
private noncomputable def stop (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  if 0 < B 1 ω then ((1 + (B 1 ω).toNNReal : ℝ≥0) : WithTop ℝ≥0) else ⊤

omit [MeasurableSpace Ω] in
private lemma stop_finite : {ω | stop B ω ≠ ⊤} = {ω | 0 < B 1 ω} := by
  ext ω; by_cases h : 0 < B 1 ω
  · refine iff_of_true ?_ h
    simp only [mem_ofPred_eq, stop, ite_eq_left h]; exact WithTop.coe_ne_top
  · simp only [mem_ofPred_eq, stop, ite_eq_right h, ne_self_iff_false, false_iff]; exact h

private lemma stopping (hm : ∀ t, Measurable (B t)) :
    IsStoppingTime (Filtration.natural B fun t ↦ (hm t).stronglyMeasurable) (stop B) := by
  intro t
  by_cases ht : 1 ≤ t
  · have h1 := ((Filtration.stronglyAdapted_natural (fun i ↦ (hm i).stronglyMeasurable)
      1).measurable).mono
        ((Filtration.natural B (fun i ↦ (hm i).stronglyMeasurable)).mono ht) le_rfl
    have he : {ω | stop B ω ≤ t} = {ω | 0 < B 1 ω} ∩ {ω | 1 + (B 1 ω).toNNReal ≤ t} := by
      ext ω; by_cases h : 0 < B 1 ω
      · simp only [mem_inter_iff, mem_ofPred_eq, stop, h, true_and]
        exact WithTop.coe_le_coe
      · simp only [mem_inter_iff, mem_ofPred_eq, stop, h, false_and, iff_false]
        exact not_le_of_gt (WithTop.coe_lt_top t)
    rw [he]; exact (measurableSet_lt measurable_const h1).inter
      (measurableSet_le (measurable_const.add (continuous_real_toNNReal.measurable.comp h1))
        measurable_const)
  · have he : {ω | stop B ω ≤ t} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, notMem_empty, iff_false]; intro h
      apply ht; by_cases hp : 0 < B 1 ω
      · have hh : 1 + (B 1 ω).toNNReal ≤ t := WithTop.coe_le_coe.mp (by simpa [stop, hp] using h)
        exact (le_add_of_nonneg_right zero_le).trans hh
      · exact ((not_le_of_gt (WithTop.coe_lt_top t)) (by simpa [stop, hp] using h)).elim
    rw [he]
    exact @MeasurableSet.empty _ (Filtration.natural B (fun i ↦ (hm i).stronglyMeasurable) t)

-- The probability of stopping is exactly one half. Within this half of the population, a
-- positive future increment has probability one half even on the event of stopping by two.
example (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t ↦ B t ω) :
    let T := stop B
    let Q := P[|{ω | T ω ≠ ⊤}]
    P {ω | T ω ≠ ⊤} = 1 / 2 ∧
      Q ({ω | 0 < B ((T ω).untopA + 1) ω - B (T ω).untopA ω} ∩ {ω | T ω ≤ ↑(2 : ℝ≥0)}) =
        (1 / 2) * Q {ω | T ω ≤ ↑(2 : ℝ≥0)} := by
  intro T Q
  have half {μ : Measure Ω} {X : Ω → ℝ} (hl : HasLaw X (gaussianReal 0 1) μ) :
      μ {ω | 0 < X ω} = 1 / 2 :=
    (hl.measure_eq (p := fun x ↦ 0 < x) measurableSet_Ioi).trans (gaussianReal_Ioi_zero one_ne_zero)
  have hmass : P {ω | T ω ≠ ⊤} = 1 / 2 := stop_finite (B := B) ▸ half (hB.hasLaw_eval 1)
  have hT := stopping hm
  obtain ⟨hZ, hi⟩ := MathlibExt.Probability.BrownianStrongMarkovWanted.IsBrownianReal.strongMarkov
    hB hm hc hT (show P {ω | T ω ≠ ⊤} ≠ 0 by rw [hmass]; norm_num)
  refine ⟨hmass, ?_⟩
  let Y (ω : Ω) (t : ℝ≥0) := B ((T ω).untopA + t) ω - B (T ω).untopA ω
  have hf : MeasurableSet[MeasurableSpace.comap Y inferInstance] {ω | 0 < Y ω 1} :=
    ((measurable_pi_apply (1 : ℝ≥0)).comp (comap_measurable Y)) measurableSet_Ioi
  have h := (Indep_iff _ _ _).1 hi _ _ hf (hT.measurable (measurableSet_Iic (a := ↑(2 : ℝ≥0))))
  change Q _ = Q {ω | 0 < Y ω 1} * Q _ at h
  rw [show Q {ω | 0 < Y ω 1} = 1 / 2 from half (hZ.hasLaw_eval 1)] at h
  exact h

end MathlibExtTest.Probability.BrownianStrongMarkov
