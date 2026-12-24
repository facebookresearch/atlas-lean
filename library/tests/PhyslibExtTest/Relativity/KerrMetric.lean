/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Relativity.KerrMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Matrix Real Set WantedExt.Physics

-- The extremal horizon is absent from the Boyer–Lindquist chart but regular in ingoing coordinates.
example :
    ![0, 1, π / 2, 0] ∉ kerrChart 1 1 ∧
      ∃ P : Matrix (Fin 4) (Fin 4) ℝ, IsUnit P ∧
        Pᵀ * kerrMetricIngoing 1 1 ![0, 1, π / 2, 0] * P = diagonal ![-1, 1, 1, 1] := by
  constructor
  · norm_num [kerrChart, kerrDelta, Matrix.cons_val]
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ :=
      kerrMetric_boyerLindquist (M := 1) (by norm_num) 1
    apply h
    · exact ⟨by change 0 < π / 2; linarith [pi_pos], by change π / 2 < π; linarith [pi_pos]⟩
    · norm_num [kerrSigma, Matrix.cons_val]

-- The Schwarzschild scalar formula is not restricted to positive Boyer–Lindquist radii.
example : coordKretschmann (kerrMetric 1 0) ![0, -1, π / 2, 0] = 48 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ :=
    kerrMetric_boyerLindquist (M := 1) (by norm_num) 0
  have hx : ![0, -1, π / 2, 0] ∈ kerrChart 1 0 := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · change 0 < π / 2
      linarith [pi_pos]
    · change π / 2 < π
      linarith [pi_pos]
    · norm_num [kerrSigma, Matrix.cons_val]
    · norm_num [kerrDelta, Matrix.cons_val]
  rw [(h rfl).1 _ hx]
  norm_num [Matrix.cons_val]
