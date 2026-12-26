/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Games.ObjectiveProfile

/-! # Tests of objective profiles without finiteness hypotheses -/

namespace Cslib.Games.Arena.Tests

universe u v w

variable {C : Type w} {Ω : Set (ωSequence C)} (G : Arena.{u, v}) (c : G.Edge → C) (x : G.Vertex)

example (h : (objectiveProfile.{u, v, w} Ω).bounded 0) :
    x ∈ winningRegion (condition c Ω) .odd :=
  (objectiveProfile_bounded_zero_iff Ω).mp h G c x

example (h : (objectiveProfile.{u, v, w} Ω).bounded 1)
    (he : x ∈ winningRegion (condition c Ω) .even) :
    winsWith (condition c Ω) .even IsPositional x :=
  ((objectiveProfile_bounded_one_iff Ω).mp h).1 G c x he

example (h : (objectiveProfile.{u, v, w} Ω).biPositional)
    (hd : (objectiveProfile.{u, v, w} Ω).determined) :
    winsWith (condition c Ω) .even IsPositional x ∨ winsWith (condition c Ω) .odd IsPositional x :=
  (objectiveProfile_biPositionallyDetermined_iff Ω).mp ⟨h, hd⟩ G c x

example (m : ℕ) (h : (objectiveProfile.{0, 0, w} Ω).bounded m) : DeterminedWithMemory Ω m :=
  (objectiveProfile_restrictToFinite Ω).2.2 m h

-- Taking edges as colors represents an arbitrary set of plays, even with parallel edges.
example (W : Set G.Play) : condition (id : G.Edge → G.Edge) (Play.edges '' W) = W := by
  ext π
  change π.edges.map id ∈ Play.edges '' W ↔ π ∈ W
  rw [ωSequence.map_id]
  constructor
  · rintro ⟨ρ, hρ, he⟩
    have h : ρ = π := Play.ext (by rw [← ρ.first_edge, he, π.first_edge]) he
    exact h ▸ hρ
  · exact fun h => ⟨π, h, rfl⟩

end Cslib.Games.Arena.Tests
