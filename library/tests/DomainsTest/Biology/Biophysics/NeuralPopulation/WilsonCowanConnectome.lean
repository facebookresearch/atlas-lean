/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.NeuralPopulation.WilsonCowanConnectome
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-! Tests for the coupled Wilson–Cowan connectome model. With the logistic function
`Real.sigmoid` as both gains every hypothesis of the model holds, and for one region without
coupling, unit weights and time constants, no refractoriness and zero inputs, the field at the
origin is `(1/2, 1/2)`, since `sigmoid 0 = 1/2`. The logistic gain of slope `2` and threshold `1`
meets the gain conditions by `logistic_gain_conditions`. -/

namespace DomainsTest.Biology.Biophysics.NeuralPopulation.WilsonCowanConnectome

open WantedExt.Biology.WilsonCowanConnectomeWanted

/-- The model with one region, no coupling, unit weights and time constants, no refractoriness,
zero inputs and the logistic gain for both populations. -/
private noncomputable def model :=
  coupled_wilson_cowan_connectome 1 le_rfl 1 1 1 1 1 1 0 0 0
    zero_le_one zero_le_one zero_le_one zero_le_one one_pos one_pos le_rfl le_rfl le_rfl
    0 (fun _ _ => le_rfl) 0 0 Real.sigmoid Real.sigmoid
    (contDiff_sigmoid.of_le le_top) (contDiff_sigmoid.of_le le_top)
    Real.sigmoid_strictMono Real.sigmoid_strictMono
    (fun u => ⟨Real.sigmoid_nonneg u, Real.sigmoid_le_one u⟩)
    (fun u => ⟨Real.sigmoid_nonneg u, Real.sigmoid_le_one u⟩)

-- At the origin with zero inputs both activities grow at rate `sigmoid 0 = 1/2`.
example : model.1 ((fun _ => 0), (fun _ => 0)) = ((fun _ => 1 / 2), (fun _ => 1 / 2)) := by
  rw [model.2.2.2 rfl rfl 0 0]
  simp

-- The defining equation of the excitatory coordinate, at a state with two different activities.
example : 1 * (model.1 ((fun _ => 2), (fun _ => 3))).1 0 =
    -2 + (1 - 0 * 2) * Real.sigmoid (1 * 2 - 1 * 3 + 0 * ∑ j, (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 j * 2
      + (0 : Fin 1 → ℝ) 0) :=
  (model.2.1 _ _ 0).1

/-- The same model with the logistic gain of slope `2` and threshold `1` for both populations,
whose gain conditions `logistic_gain_conditions` supplies. -/
private noncomputable def logisticModel :=
  coupled_wilson_cowan_connectome 1 le_rfl 1 1 1 1 1 1 0 0 0
    zero_le_one zero_le_one zero_le_one zero_le_one one_pos one_pos le_rfl le_rfl le_rfl
    0 (fun _ _ => le_rfl) 0 0 _ _
    (logistic_gain_conditions two_pos 1).1 (logistic_gain_conditions two_pos 1).1
    (logistic_gain_conditions two_pos 1).2.1 (logistic_gain_conditions two_pos 1).2.1
    (logistic_gain_conditions two_pos 1).2.2 (logistic_gain_conditions two_pos 1).2.2

-- Its excitatory coordinate at the origin is the logistic gain at the origin.
example : (logisticModel.1 ((fun _ => 0), (fun _ => 0))).1 0 =
    (1 + Real.exp (-(2 * (0 - 1))))⁻¹ := by
  rw [logisticModel.2.2.2 rfl rfl 0 0]
  simp

end DomainsTest.Biology.Biophysics.NeuralPopulation.WilsonCowanConnectome
