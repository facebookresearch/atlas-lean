/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Games.ArenaMemory

/-!
# Positionality and memory on arbitrary arenas

`objectiveProfile` tests the same objective on every edge coloring of every arena in the
chosen vertex and edge universes. Unlike `OnFiniteGames`, it imposes no finiteness condition
on either carrier. Eve is `Player.even` and Adam is `Player.odd`.
-/

@[expose] public section

namespace Cslib.Games.Arena

universe u v w

/-- Propositions recording positionality, determinacy and memory bounds for an objective. -/
structure ObjectiveProfile where
  /-- Whether each win by the given player can be achieved positionally. -/
  positional : Player → Prop
  /-- Whether the two winning regions cover every start. -/
  determined : Prop
  /-- Whether, at each start, Eve wins within the given state bound or Adam wins unrestricted. -/
  bounded : ℕ → Prop

/-- Eve's positional upgrade together with determinacy. -/
def ObjectiveProfile.positionallyDetermined (P : ObjectiveProfile) : Prop :=
  P.positional .even ∧ P.determined

/-- Both players can upgrade their own wins, without a coverage requirement. -/
def ObjectiveProfile.biPositional (P : ObjectiveProfile) : Prop :=
  P.positional .even ∧ P.positional .odd

/-- Both players' positional upgrades together with determinacy. -/
def ObjectiveProfile.biPositionallyDetermined (P : ObjectiveProfile) : Prop :=
  P.biPositional ∧ P.determined

/-- For every arena with vertices in `Type u` and edges in `Type v` and every edge coloring,
use `Ω` on the resulting color streams. At each start, `positional p` upgrades a win by `p`
to a positional win, `determined` requires a winner, and `bounded m` requires a win by Eve
with at most `m` memory states or an unrestricted win by Adam. -/
def objectiveProfile {C : Type w} (Ω : Set (ωSequence C)) : ObjectiveProfile where
  positional p := ∀ (G : Arena.{u, v}) (c : G.Edge → C) (x : G.Vertex),
    x ∈ winningRegion (condition c Ω) p → winsWith (condition c Ω) p IsPositional x
  determined := ∀ (G : Arena.{u, v}) (c : G.Edge → C), Determined (condition c Ω)
  bounded m := ∀ (G : Arena.{u, v}) (c : G.Edge → C) (x : G.Vertex),
    winsWith (condition c Ω) .even (UsesAtMost · m) x ∨ x ∈ winningRegion (condition c Ω) .odd

variable {C : Type w} (Ω : Set (ωSequence C))

/-- Eve's positional upgrade and coverage for `Ω` hold exactly when, at each start in every
colored arena in the chosen universes, Eve wins with at most one state or Adam wins. -/
theorem objectiveProfile_bounded_one_iff :
    (objectiveProfile.{u, v, w} Ω).bounded 1 ↔
      (objectiveProfile.{u, v, w} Ω).positionallyDetermined := by
  simp only [objectiveProfile, ObjectiveProfile.positionallyDetermined, winsWith,
    usesAtMost_one_iff]
  constructor
  · intro h
    constructor
    · intro G c x he
      exact (h G c x).resolve_right (Set.disjoint_left.mp (disjoint_winningRegion _) he)
    · intro G c x
      exact (h G c x).imp_left fun ⟨σ, _, hσ⟩ => ⟨σ, hσ⟩
  · rintro ⟨hp, hd⟩ G c x
    exact (hd G c x).imp_left (hp G c x)

/-- Both positional upgrades and coverage hold for `Ω` exactly when, in every colored arena
in the chosen universes, one player wins positionally from each start. -/
theorem objectiveProfile_biPositionallyDetermined_iff :
    (objectiveProfile.{u, v, w} Ω).biPositionallyDetermined ↔
      ∀ (G : Arena.{u, v}) (c : G.Edge → C) (x : G.Vertex),
        winsWith (condition c Ω) .even IsPositional x ∨
        winsWith (condition c Ω) .odd IsPositional x := by
  constructor
  · rintro ⟨⟨he, ho⟩, hd⟩ G c x
    exact (hd G c x).imp (he G c x) (ho G c x)
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro G c x he
      apply (h G c x).resolve_right
      rintro ⟨τ, _, hτ⟩
      exact Set.disjoint_left.mp (disjoint_winningRegion _) he ⟨τ, hτ⟩
    · intro G c x ho
      apply (h G c x).resolve_left
      rintro ⟨σ, _, hσ⟩
      exact Set.disjoint_left.mp (disjoint_winningRegion _) ⟨σ, hσ⟩ ho
    · intro G c x
      exact (h G c x).imp (fun ⟨σ, _, hσ⟩ => ⟨σ, hσ⟩) (fun ⟨τ, _, hτ⟩ => ⟨τ, hτ⟩)

/-- The zero-state bound holds for `Ω` exactly when Adam wins from every start in every
colored arena in the chosen universes. -/
theorem objectiveProfile_bounded_zero_iff :
    (objectiveProfile.{u, v, w} Ω).bounded 0 ↔
      ∀ (G : Arena.{u, v}) (c : G.Edge → C) (x : G.Vertex),
        x ∈ winningRegion (condition c Ω) .odd := by
  constructor
  · intro h G c x
    exact (h G c x).resolve_left fun ⟨σ, hs, _⟩ => not_usesAtMost_zero σ hs
  · exact fun h G c x => Or.inr (h G c x)

/-- For vertex and edge types in `Type 0`, positionality for either player, determinacy and
each memory bound for `Ω` separately imply their finite-arena counterparts. -/
theorem objectiveProfile_restrictToFinite :
    (∀ p, (objectiveProfile.{0, 0, w} Ω).positional p → PositionalFor p Ω) ∧
    ((objectiveProfile.{0, 0, w} Ω).determined → ObjectiveDetermined Ω) ∧
    (∀ m, (objectiveProfile.{0, 0, w} Ω).bounded m → DeterminedWithMemory Ω m) :=
  ⟨fun _ h G _ _ => h G, fun h G _ _ => h G, fun _ h G _ _ => h G⟩

end Cslib.Games.Arena
