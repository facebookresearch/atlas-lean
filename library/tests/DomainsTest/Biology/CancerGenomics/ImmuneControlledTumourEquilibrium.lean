/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ImmuneControlledTumourEquilibrium
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Tests for the stationary immune problem of the equilibrium phase

Witnesses for the declarations of
`Domains.Biology.CancerGenomics.ImmuneControlledTumourEquilibrium` on the unit ball of `ℝ`, with
all the constants equal to `1`, no activation source (`R = 0`), `δ = 1` and `σ = 0`:

* the zero function is the chemoattractant with the zero gradient;
* the zero function is a stationary solution for every tumour mass, with the death rate `0`;
* the data are in the `Model.Setting`, but are not admissible, as `R` vanishes;
* with the activation source `R = 1` instead the data are admissible, and, with the chemoattractant
  `0` of zero gradient, satisfy all the hypotheses of `exists_unique_equilibriumMass` together.
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH1On MemH10On)
open Domains.Biology.CancerGenomics.ImmuneControlledTumourEquilibrium

namespace DomainsTest.Biology.CancerGenomics.ImmuneControlledTumourEquilibrium

/-- The data: the unit ball of `ℝ`, all the constants `1`, no source. -/
noncomputable def model : Model 1 where
  Ω := Metric.ball 0 1
  γ := 1
  D := 1
  χ := 1
  K := 1
  R := 0
  δ := fun _ => 1
  σ := 0

theorem isWeakPartialDerivOn_zero (U : Set (E 1)) (i : Fin 1) :
    IsWeakPartialDerivOn U i (0 : E 1 → ℝ) 0 := by
  intro φ _
  simp

theorem isWeakGradientOn_zero (U : Set (E 1)) : IsWeakGradientOn U (0 : E 1 → ℝ) (fun _ => 0) :=
  fun i => ⟨MemLp.zero, isWeakPartialDerivOn_zero U i⟩

theorem partialDeriv_zero (i : Fin 1) : partialDeriv i (0 : E 1 → ℝ) = 0 := by
  funext x
  simp only [partialDeriv, Pi.zero_apply]
  have : fderiv ℝ (fun _ : E 1 => (0 : ℝ)) x = 0 := fderiv_const_apply _
  simp

theorem memH10On_zero (U : Set (E 1)) : MemH10On U (0 : E 1 → ℝ) := by
  refine ⟨MemLp.zero, fun _ => 0, fun i => ⟨MemLp.zero, isWeakPartialDerivOn_zero U i⟩,
    fun _ => 0, fun _ => ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, ?_, fun i => ?_⟩
  · simp
  · simp [partialDeriv_zero]

example : model.Setting := by
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, ?_, by simp [model], by simp [model],
    by simp [model], by simp [model], ?_, ?_, ?_⟩
  · exact ⟨⟨0, by simp [model]⟩, (convex_ball (0 : E 1) 1).isPreconnected⟩
  · simp [model]
  · have : Fact (volume (Metric.ball (0 : E 1) 1) < ⊤) := ⟨measure_ball_lt_top⟩
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E 1) 1)) :=
      Restrict.isFiniteMeasure _
    exact memLp_const (μ := volume.restrict (Metric.ball (0 : E 1) 1)) (1 : ℝ)
  · simp [model]

/-- The zero function with the zero gradient is the chemoattractant of these data. -/
example : model.IsPotential 0 (fun _ => 0) := by
  refine ⟨⟨MemLp.zero, fun i => ⟨0, MemLp.zero, isWeakPartialDerivOn_zero _ i⟩⟩,
    isWeakGradientOn_zero _, fun ψ Dψ _ _ => ?_⟩
  simp [model]

/-- Without a source the zero function is a stationary solution for every tumour mass. -/
example (μ : ℝ) : model.IsStationarySolution (fun _ => 0) μ 0 :=
  ⟨memH10On_zero _, fun _ => 0, isWeakGradientOn_zero _, fun φ _ => by simp [model]⟩

/-- The data are not admissible: the activation source vanishes. -/
example : ¬ model.Admissible := fun h => h.2.2.2.1 (by simp [model])

/-- The data with the activation source `R = 1`. -/
noncomputable def modelSource : Model 1 := { model with R := fun _ => 1 }

theorem volume_restrict_ball_ne_zero : volume.restrict (Metric.ball (0 : E 1) 1) ≠ 0 := by
  rw [Ne, Measure.restrict_eq_zero]
  exact (Metric.measure_ball_pos volume 0 one_pos).ne'

theorem modelSource_setting : modelSource.Setting := by
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, ?_, by simp [modelSource, model],
    by simp [modelSource, model], by simp [modelSource, model], by simp [modelSource, model],
    ?_, ?_, ?_⟩
  · exact ⟨⟨0, by simp [modelSource, model]⟩, (convex_ball (0 : E 1) 1).isPreconnected⟩
  all_goals
    have : Fact (volume (Metric.ball (0 : E 1) 1) < ⊤) := ⟨measure_ball_lt_top⟩
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E 1) 1)) :=
      Restrict.isFiniteMeasure _
  · exact memLp_const (μ := volume.restrict (Metric.ball (0 : E 1) 1)) (1 : ℝ)
  · exact memLp_const (μ := volume.restrict (Metric.ball (0 : E 1) 1)) (1 : ℝ)
  · simp [modelSource, model]

/-- With the source `R = 1` the data are admissible. -/
theorem modelSource_admissible : modelSource.Admissible := by
  refine ⟨modelSource_setting, Filter.Eventually.of_forall fun x => ?_,
    Filter.Eventually.of_forall fun x => ?_, ?_, ?_⟩
  · simp [modelSource]
  · simp [modelSource, model]
  · intro h
    refine volume_restrict_ball_ne_zero ?_
    have h' : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : E 1) 1), False := by
      filter_upwards [h] with x hx
      simp [modelSource] at hx
    simpa [Filter.eventually_false_iff_eq_bot, ae_eq_bot] using h'
  · intro h
    refine volume_restrict_ball_ne_zero ?_
    have h' : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : E 1) 1), False := by
      filter_upwards [h] with x hx
      simp [modelSource, model] at hx
    simpa [Filter.eventually_false_iff_eq_bot, ae_eq_bot] using h'

/-- The hypotheses of `exists_unique_equilibriumMass` hold together for these data: admissible data,
the zero chemoattractant with the zero gradient, which is bounded. -/
example : modelSource.Admissible ∧ modelSource.IsPotential 0 (fun _ => 0) ∧
    ∃ M : ℝ, ∀ _ : Fin 1, ∀ᵐ x ∂volume.restrict modelSource.Ω, |(fun _ => (0 : ℝ)) x| ≤ M := by
  refine ⟨modelSource_admissible, ?_, 0, fun _ => Filter.Eventually.of_forall fun x => by simp⟩
  refine ⟨⟨MemLp.zero, fun i => ⟨0, MemLp.zero, isWeakPartialDerivOn_zero _ i⟩⟩,
    isWeakGradientOn_zero _, fun ψ Dψ _ _ => ?_⟩
  simp [modelSource, model]

/-- Its death rate is `0`, so no positive death rate is reached. -/
example : model.killRate 0 = 0 := by
  simp [Model.killRate]

end DomainsTest.Biology.CancerGenomics.ImmuneControlledTumourEquilibrium
