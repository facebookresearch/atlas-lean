/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.InvasionRateCoexistence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

open PopulationDynamics.Invasion MeasureTheory Matrix Set
open scoped NNReal ENNReal

-- The Itô correction can reverse the sign of the deterministic per-capita growth.
example (z : State 1 1) : invasionRate
    (logGrowth (fun _ _ => 1) (fun _ _ => 2) (fun _ _ => 1)) (Measure.dirac z) 0 = -1 := by
  simp [invasionRate, logGrowth]
  norm_num

-- The point mass at the empty community is a boundary law for identity transitions.
example : IsBoundaryLaw (fun _ => ProbabilityTheory.Kernel.id)
    (Measure.dirac ((0, 0) : State 2 1)) := by
  refine ⟨inferInstance, fun _ => ?_, ?_⟩
  · simp [ProbabilityTheory.Kernel.Invariant]
  · rw [Measure.dirac_apply]
    simp

-- In a PDMP, the covariance has no effect on the invasion rate.
example (f : Fin 2 → State 2 2 → ℝ) (σ : Matrix (Fin 2) (Fin 2) ℝ) (i) (z) :
    logGrowth f (fun _ _ => 0) σ i z = f i z := by simp [logGrowth]

-- Checking the two vertices of a rate segment is not enough: each is repelling, but their
-- equal mixture has no positive coordinate.
example : let a : Fin 2 → ℝ := ![1, -2]
    let b : Fin 2 → ℝ := ![-2, 1]
    (∃ i, 0 < a i) ∧ (∃ i, 0 < b i) ∧ ¬ ∃ i, 0 < (a i + b i) / 2 := by
  dsimp only
  refine ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ?_⟩
  rintro ⟨i, hi⟩
  fin_cases i <;> norm_num at hi

-- The two resident zeroes do not obstruct mutual invasion on the whole three-vertex hull.
example (v : Fin 2 → ℝ) (hv : v ∈ convexHull ℝ ({![1, 2], ![0, 3], ![4, 0]} : Set (Fin 2 → ℝ))) :
    ∃ i, 0 < v i := by
  apply two_species_mutual_invasion (o := ![1, 2]) (a := ![0, 3]) (b := ![4, 0]) _ _ _ v hv
  · intro i; fin_cases i <;> norm_num
  · norm_num
  · norm_num
