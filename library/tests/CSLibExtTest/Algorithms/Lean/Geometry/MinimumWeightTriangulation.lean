/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.Geometry.MinimumWeightTriangulation

open MathlibExt.Geometry.SteinerRatio
noncomputable section

namespace Cslib.Algorithms.Lean.Geometry.MinimumWeightTriangulation

local notation "Pt" => ℝ × ℝ
local notation "Tri" => Pt × Pt × Pt

private def lower : Tri := ((0, 0), (1, 0), (0, 1))
private def upper : Tri := ((1, 1), (0, 1), (1, 0))

-- The shared diagonal occurs with opposite orientations in the two triples.
example :
    let T := ({lower, upper} : Finset Tri)
    let p : Pt := (1, 0)
    let q : Pt := (0, 1)
    weight T = ‖(!₂[p.1, p.2] : Plane) - !₂[q.1, q.2]‖ +
      ∑ e ∈ (edges T).erase s(p, q), edgeLength (e.map fun x => !₂[x.1, x.2]) := by
  apply weight_eq_add_erase
  rw [mem_edges]
  exact ⟨upper, by simp, by simp [upper, vertices], by simp [upper, vertices], by simp⟩

example : s((0, 0), (1, 1)) ∉ edges {lower, upper} := by
  simp [mem_edges, lower, upper, vertices]

-- The single-triangle site set meets the noncollinearity hypothesis.
example : IsMinimumWeightTriangulation (vertices lower) {lower} ↔
    isTriangulation (vertices lower) {lower} ∧
      ∀ U, isTriangulation (vertices lower) U → weight {lower} ≤ weight U := by
  apply isMinimumWeightTriangulation_iff
  apply not_collinear
  norm_num [lower, planarTurn, Matrix.det_fin_two_of]

end Cslib.Algorithms.Lean.Geometry.MinimumWeightTriangulation
