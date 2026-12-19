/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum
import MathlibExt.Dynamics.Ergodic.MeanErgodicFlow

/-!
# Regression controls for time averages of a measure-preserving flow

The identity flow fixes every observable and its time averages are the original observable
at nonzero times. On a two-atom probability space, that same flow is not ergodic.
-/

open Filter MeasureTheory Set
open MathlibExt.Dynamics.Ergodic.MeanErgodicFlow
open scoped ENNReal Topology

private def identityFlow {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    MeasurePreservingFlow X μ where
  timeMap _ := id
  timeMap_zero := rfl
  timeMap_add _ _ := rfl
  measurable_timeMap := measurable_snd
  measurePreserving_timeMap _ := MeasurePreserving.id μ

private theorem identityFlow_koopman {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (t : ℝ) (f : Lp ℝ 2 μ) : (identityFlow μ).koopmanAt t f = f := by
  change Lp.compMeasurePreserving id (MeasurePreserving.id μ) f = f
  exact Lp.compMeasurePreserving_id_apply f

/-- At every positive or negative nonzero time, the average of a fixed observable is itself. -/
example {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : Lp ℝ 2 μ)
    {T : ℝ} (hT : T ≠ 0) : (identityFlow μ).timeAverage f T = f := by
  simp_rw [MeasurePreservingFlow.timeAverage, identityFlow_koopman, intervalIntegral.integral_const,
    sub_zero, smul_smul, inv_mul_cancel₀ hT, one_smul]

/-- The projection in the time-average limit fixes all observables for the identity flow. -/
example {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : Lp ℝ 2 μ) :
    Tendsto ((identityFlow μ).timeAverage f) atTop (𝓝 f) := by
  have hc : Continuous fun t => (identityFlow μ).koopmanAt t f := by
    simp only [identityFlow_koopman]
    exact continuous_const
  have hv : f ∈ (identityFlow μ).invariants :=
    ((identityFlow μ).mem_invariants f).2 fun t => identityFlow_koopman μ t f
  simpa only [Submodule.starProjection_eq_self_iff.mpr hv] using
    (identityFlow μ).tendsto_timeAverage_koopman f hc

private noncomputable def twoAtoms : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private instance : IsProbabilityMeasure twoAtoms where
  measure_univ := by
    simpa [twoAtoms, smul_apply] using ENNReal.inv_two_add_inv_two

/-- The identity flow of a fair two-atom probability measure is not ergodic. -/
example : ¬ (identityFlow twoAtoms).IsErgodic := by
  intro h
  have e := h {true} (measurableSet_singleton _) (fun _ => by
    change id ⁻¹' ({true} : Set Bool) =ᵐ[twoAtoms] {true}
    rw [preimage_id])
  have hm : twoAtoms {true} = 1 / 2 := by norm_num [twoAtoms, smul_apply]
  have hs : ({true} : Set Bool)ᶜ = {false} := by
    ext x
    cases x <;> simp
  have hc : twoAtoms ({true} : Set Bool)ᶜ = 1 / 2 := by
    rw [hs]
    norm_num [twoAtoms, smul_apply]
  rw [hm, hc] at e
  norm_num at e

/-- Ergodicity of the one-point identity flow does not require normalization of its measure. -/
example : (identityFlow ((2 : ℝ≥0∞) • Measure.dirac ())).IsErgodic := by
  intro s _ _
  by_cases hm : () ∈ s
  · right
    simp [smul_apply, Measure.dirac_apply', hm]
  · left
    simp [smul_apply, Measure.dirac_apply', hm]
