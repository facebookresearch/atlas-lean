/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.FeldmanVondrakStability

open MeasureTheory CSLibExt.MachineLearning.GeneralizationBounds

-- A predictor independent of its training sample has only the sampling term at every sample size.
example {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    (f : Z → ℝ) (hf : Measurable f) (hb : ∀ z, f z ∈ Set.Icc 0 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (δ : ℝ) (_ : δ ∈ Set.Ioo 0 1),
      1 - δ ≤ (Measure.pi fun _ : Fin n => ν).real
        {S | |(∫ z, f z ∂ν) - (1 / n : ℝ) * ∑ i, f (S i)| ≤
          C * Real.sqrt ((1 + Real.log (1 / δ)) / n)} := by
  obtain ⟨C, hC, h⟩ := feldmanVondrak_highProbability_generalization
  refine ⟨C, hC, ?_⟩
  intro n _ δ hδ
  have hs : IsUniformlyStable (fun _ : Unit => f) (fun _ : Fin n → Z => ()) 0 := by
    intro S i z' z
    simp
  simpa only [risk, empiricalRisk, zero_mul, zero_add] using
    h Z Unit n ν (fun _ => f) (fun _ => ()) 0 δ le_rfl hδ (hf.comp measurable_snd)
      (fun _ => hb) hs

-- At n = 1, log n removes the stability term even when the predictor uses its only observation.
example {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    (L : Z → Z → ℝ) (hm : Measurable fun p : Z × Z => L p.1 p.2)
    (hb : ∀ x z, L x z ∈ Set.Icc 0 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (_ : δ ∈ Set.Ioo 0 1),
      1 - δ ≤ (Measure.pi fun _ : Fin 1 => ν).real
        {S | |risk L ν (S 0) - L (S 0) (S 0)| ≤ C * Real.sqrt (1 + Real.log (1 / δ))} := by
  obtain ⟨C, hC, h⟩ := feldmanVondrak_highProbability_generalization
  refine ⟨C, hC, ?_⟩
  intro δ hδ
  let A (S : Fin 1 → Z) := S 0
  have hs : IsUniformlyStable L A 1 := by
    intro S i z' z
    linarith [(hb (A (Function.update S i z')) z).2, (hb (A S) z).1]
  have hmA : Measurable fun p : (Fin 1 → Z) × Z => L (A p.1) p.2 := by
    change Measurable ((fun w : Z × Z => L w.1 w.2) ∘ fun p : (Fin 1 → Z) × Z => (p.1 0, p.2))
    exact hm.comp (((measurable_pi_apply (0 : Fin 1)).comp measurable_fst).prodMk measurable_snd)
  simpa [A, empiricalRisk] using h Z Z 1 ν L A 1 δ zero_le_one hδ hmA (fun S => hb (A S)) hs
