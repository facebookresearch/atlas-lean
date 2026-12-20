/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AngularSynchronizationSDPTightness

/-!
# Tightness and feasibility in the angular synchronization model
-/

open Matrix
open scoped ComplexOrder
open MathlibExt.Probability.AngularSynchronizationShared
open MathlibExt.Probability.AngularSynchronizationSDPTightnessAMR27Problem1002Wanted

example {n : ℕ} (z : Fin n → ℂ) (hz : IsPhaseVector z) :
    IsSDPFeasible (vecMulVec z (star z)) := by
  refine ⟨posSemidef_vecMulVec_self_star z, ?_⟩
  intro i
  change z i * (starRingEnd ℂ) (z i) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz i]
  norm_num

example {n : ℕ} (z : Fin n → ℂ) (ω : Fin n × Fin n × Fin 2 → ℝ) :
    measurementMatrix z 0 ω = vecMulVec z (star z) := by
  simp [measurementMatrix]

example (z : (n : ℕ) → Fin n → ℂ) (hz : ∀ n, IsPhaseVector (z n)) :
    Filter.Tendsto (fun n => noiseMeasure n {ω | ¬ SDPIsTight (measurementMatrix (z n) 0 ω)})
      Filter.atTop (nhds 0) := by
  obtain ⟨c, hc, h⟩ := angularSynchronizationSDPTight_holds
  exact h (fun _ => 0) z (fun n => ⟨le_rfl, mul_nonneg hc.le (Real.sqrt_nonneg _)⟩) hz
