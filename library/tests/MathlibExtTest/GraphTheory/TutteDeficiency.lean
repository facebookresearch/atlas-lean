/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.TutteDeficiency

@[expose] public section

open MathlibExt.GraphTheory.TutteDeficiencyWanted

namespace MathlibExtTest.GraphTheory.TutteDeficiency

/-- The complete graph on three vertices: connected, of odd order. -/
def tri : SimpleGraph (Fin 3) := ⊤

/-- The complete graph on four vertices: connected, of even order. -/
def quad : SimpleGraph (Fin 4) := ⊤

/-- The Tutte deficiency of the triangle is nonnegative: it is at least its number of odd
components, which is nonnegative. -/
theorem tri_tutteDeficiency_nonneg : 0 ≤ tutteDeficiency tri :=
  le_trans (tutte_deficiency_properties tri).2.1 (tutte_deficiency_properties tri).1

/-- Every vertex-set deficiency of the triangle is odd: each is congruent to `3` mod two. -/
theorem tri_vertexSetDeficiency_odd (X : Set (Fin 3)) : Odd (vertexSetDeficiency tri X) := by
  have h := (tutte_deficiency_properties tri).2.2 X
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  rw [Int.modEq_iff_dvd] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨1 - k, by omega⟩

/-- Every vertex-set deficiency of the quad is even: each is congruent to `4` mod two. -/
theorem quad_vertexSetDeficiency_even (X : Set (Fin 4)) :
    Even (vertexSetDeficiency quad X) := by
  have h := (tutte_deficiency_properties quad).2.2 X
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  rw [Int.modEq_iff_dvd] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨2 - k, by omega⟩

/-- Deleting nothing from the triangle leaves an odd deficiency. -/
theorem tri_empty_odd : Odd (vertexSetDeficiency tri ∅) := tri_vertexSetDeficiency_odd ∅

/-- Deleting one vertex from the quad leaves an even deficiency. -/
theorem quad_singleton_even : Even (vertexSetDeficiency quad {0}) :=
  quad_vertexSetDeficiency_even {0}

end MathlibExtTest.GraphTheory.TutteDeficiency
