/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.SignCells

/-! # An eight-way partition and exclusion of zero values -/

namespace MathlibExt.Geometry.MotionIncidences

example (S : Finset (Fin 4 → ℝ)) :
    ∃ fs : List (MvPolynomial (Fin 4) ℝ), fs.prod.IsHomogeneous 9 ∧ fs.prod ≠ 0 ∧
      ∀ s, 8 * (cell S id fs s).card ≤ S.card := by
  obtain ⟨fs, _, hp, hn, h⟩ := partition S id 1
  exact ⟨fs, hp, hn, h⟩

example (S : Finset (Fin 4 → ℝ)) (s : List Bool) : cell S id [0] s = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  simpa using (mem_cell.mp hx).2.1

end MathlibExt.Geometry.MotionIncidences
