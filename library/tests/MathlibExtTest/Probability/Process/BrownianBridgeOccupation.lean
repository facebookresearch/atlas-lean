/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BrownianBridgeOccupation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum

/-! # Finite and continuous occupation laws of a Brownian bridge -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.BrownianBridgeOccupation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

-- The zero endpoint is not counted: with seven cells, all six interior vertices can be positive.
example (hB : IsPreBrownianReal B P) :
    let N (ω : Ω) := (Finset.univ.filter fun i : Fin 7 ↦
      0 < B ((i.val : ℝ≥0) / 7) ω - ((i.val : ℝ) / 7) * B 1 ω).card
    P.real {ω | N ω = 6} = 1 / 7 ∧ P.real {ω | N ω = 7} = 0 := by
  constructor
  · simpa using hB.bridge_positive_grid_count (by decide : 0 < 7) 6
  · simpa using hB.bridge_positive_grid_count (by decide : 0 < 7) 7

private noncomputable abbrev A (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :=
  volume.real {t : ℝ | t ∈ Ico 0 1 ∧ 0 < B t.toNNReal ω - t * B 1 ω}

-- The chance that the positive-time fraction lies between one third and three quarters.
example (hB : IsBrownianReal B P) : P.real {ω | A B ω ∈ Ico (1 / 3) (3 / 4)} = 5 / 12 := by
  have he := hB.bridge_positive_occupation.measure_eq (p := fun x ↦ x ∈ Ico (1 / 3) (3 / 4))
    measurableSet_Ico
  have hs : Ico (1 / 3 : ℝ) (3 / 4) ⊆ Ico 0 1 := Ico_subset_Ico (by norm_num) (by norm_num)
  rw [measureReal_def, he]
  change ((volume.restrict (Ico 0 1)) (Ico (1 / 3 : ℝ) (3 / 4))).toReal = _
  rw [Measure.restrict_apply measurableSet_Ico, inter_eq_left.2 hs, Real.volume_Ico]; norm_num

-- The expected square of the positive-time fraction is one third.
example (hB : IsBrownianReal B P) : (∫ ω, (A B ω) ^ 2 ∂P) = 1 / 3 := by
  have h := hB.bridge_positive_occupation.integral_comp
    (f := fun x ↦ x ^ 2) ((measurable_id.pow_const 2).aestronglyMeasurable)
  change (∫ ω, (A B ω) ^ 2 ∂P) = ∫ x in Ico 0 1, x ^ 2 at h
  rw [h, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_pow]; norm_num

end MathlibExtTest.Probability.BrownianBridgeOccupation
