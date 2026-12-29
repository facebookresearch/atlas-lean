/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Forest

open ProbabilityTheory ProbabilityTheory.SizeDependentBranching Filter MeasureTheory
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped NNReal ENNReal

-- The zero-rate process makes only dummy jumps, even from the empty state.
example (A : Finset (List ℕ)) :
    ∀ᵐ ω ∂stepLaw (fun _ _ ↦ 0), Tendsto
      (JumpHold.jumpTime (holdRate fun _ _ ↦ 0) A ω) atTop atTop :=
  ae_tendsto_jumpTime (b := 1) le_rfl (by simp) A

-- Unbounded death rates do not contribute to the bound.
example (d : ℕ → ℝ≥0) :
    let L := fun n j ↦ if j = 0 then d n else 0
    ∀ᵐ ω ∂stepLaw L, Tendsto (JumpHold.jumpTime (holdRate L) {[]} ω) atTop atTop := by
  intro L
  apply ae_tendsto_jumpTime (b := 1) le_rfl
  intro n _
  have h (j : ℕ) : (j : ℝ≥0∞) * L n j = 0 := by by_cases hj : j = 0 <;> simp [L, hj]
  simp [h]

-- A prefix with no observation times still records the clock cutoff.
example {Λ : ℕ → ℕ → ℕ → ℝ≥0} {ρ : ℕ → ℝ≥0} {T : ℕ → Steps → ℝ≥0}
    (h : IsGeneralizedLogistic Λ ρ T) (d : ℝ) :
    let p := fun L ↦ stepLaw L {ω | d < JumpHold.jumpTime (holdRate L) {[]} ω 1}
    Tendsto (fun κ ↦ p (Λ κ)) atTop (nhds (p (fun _ ↦ ρ))) := by
  let p := fun L ↦ stepLaw L {ω | d < JumpHold.jumpTime (holdRate L) {[]} ω 1}
  have he (L) : (∫⁻ ω, if d < JumpHold.jumpTime (holdRate L) {[]} ω 1 then (1 : ℝ≥0∞)
      else 0 ∂stepLaw L) = p L := by
    have hm := (measurable_jumpTime L {[]} 1).mono (stepPast.le 1) le_rfl
    simpa [Set.indicator, p] using lintegral_indicator_one (μ := stepLaw L)
      (measurableSet_lt (measurable_const (a := d)) hm)
  simpa only [he] using h.tendsto_prefix one_pos (r := 0) (fun _ ↦ 0) d (fun _ _ ↦ 1)
    (fun _ _ ↦ le_rfl)
