/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.OccupationKetsLadderRelations

/-!
# Tests for the bosonic ladder relations of the occupation shifts

The tests extract the creation and annihilation maps of
`MathlibExt.Physics.occupationKets_ladderMaps` for two oscillator labels and apply
`MathlibExt.Physics.occupationKets_ladderRelations` to them: lowering after raising minus raising
after lowering is the identity for one mode and zero across the two modes, and the two lowering
maps commute. The last test reads the identity for one mode from
`MathlibExt.Physics.occupationKets_ladderMaps_ladderRelations`.
-/

namespace MathlibExtTest.Physics.OccupationKetsLadderRelations

/-- For the maps of the ladder-map theorem with two labels, the commutator of lowering and
raising the same mode is the identity, it vanishes across the two modes, and the two lowering
maps commute. -/
example : ∃ creation annihilation : Fin 2 → Module.End ℂ ((Fin 2 → ℕ) →₀ ℂ),
    annihilation 0 * creation 0 - creation 0 * annihilation 0 = 1 ∧
      annihilation 0 * creation 1 - creation 1 * annihilation 0 = 0 ∧
      annihilation 0 * annihilation 1 = annihilation 1 * annihilation 0 := by
  obtain ⟨core, _, h⟩ := MathlibExt.Physics.occupationKets_ladderMaps (Fin 2)
  obtain ⟨_, _, _, _, _, operators, hspec, _⟩ := h
  obtain ⟨hc, ha, hz, _⟩ := hspec
  have hrel := MathlibExt.Physics.occupationKets_ladderRelations (Fin 2)
    operators.1 operators.2.1 hc ha hz
  refine ⟨operators.1, operators.2.1, ?_, ?_, ?_⟩
  · simpa using (hrel 0 0).1
  · simpa using (hrel 0 1).1
  · exact sub_eq_zero.mp (hrel 0 1).2.1

/-- For two labels, the maps of the finite-mode corollary have the identity as the commutator of
lowering and raising the same mode. -/
example : ∃ creation annihilation : Fin 2 → Module.End ℂ ((Fin 2 → ℕ) →₀ ℂ),
    annihilation 0 * creation 0 - creation 0 * annihilation 0 = 1 := by
  obtain ⟨c, a, -, -, -, h⟩ :=
    MathlibExt.Physics.occupationKets_ladderMaps_ladderRelations (Fin 2)
  exact ⟨c, a, by simpa using (h 0 0).1⟩

end MathlibExtTest.Physics.OccupationKetsLadderRelations
