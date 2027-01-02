/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HellingerDistanceMetric

/-!
# Tests for `MathlibExt.Probability.HellingerDistanceMetric`

* With `hellingerDist_self`: for finite measures, distance zero holds exactly for equal measures.
* With `hellingerDist_comm`: the reverse triangle inequality
  `|d(μ, ρ) - d(ν, ρ)| ≤ d(μ, ν)`.
* The point masses at `true` and at `false` on `Bool` are at positive distance.
-/

namespace MathlibExtTest.Probability.HellingerDistanceMetric

open MeasureTheory MathlibExt.Probability.HellingerDistance

variable {Ω : Type*} [MeasurableSpace Ω]

-- Test section: distance zero exactly for equal finite measures.
example (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerDist μ ν = 0 ↔ μ = ν :=
  ⟨(hellingerDist_triangle_and_eq_of_eq_zero μ ν ν).2, fun h => h ▸ hellingerDist_self μ⟩

-- Test section: the reverse triangle inequality.
example (μ ν ρ : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    |hellingerDist μ ρ - hellingerDist ν ρ| ≤ hellingerDist μ ν := by
  have h1 := (hellingerDist_triangle_and_eq_of_eq_zero μ ν ρ).1
  have h2 := (hellingerDist_triangle_and_eq_of_eq_zero ν μ ρ).1
  rw [hellingerDist_comm ν μ] at h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

-- Test section: distinct point masses are at positive distance.
example : 0 < hellingerDist (Measure.dirac true) (Measure.dirac false) := by
  refine lt_of_le_of_ne (hellingerDist_nonneg _ _) fun h => ?_
  have heq := (hellingerDist_triangle_and_eq_of_eq_zero (Measure.dirac true)
    (Measure.dirac false) (Measure.dirac false)).2 h.symm
  have := congrArg (fun m : Measure Bool => m {true}) heq
  simp at this

end MathlibExtTest.Probability.HellingerDistanceMetric
