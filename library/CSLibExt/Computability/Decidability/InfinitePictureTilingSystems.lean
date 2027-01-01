/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Topology.Constructions

/-!
# Tiling systems and their acceptance conditions on infinite pictures

An ω-picture over an alphabet `α` labels the positions of `ℕ × ℕ`: the positions `(i, 0)` and
`(0, i)` carry a border letter `#`, here `none`, and every other position carries a letter `a` of
`α`, here `some a`. A tiling system has finitely many states and finitely many tiles, each a
`2 × 2` block of pairs of a label and a state. A run of a tiling system on an ω-picture labels
every position with a state so that every `2 × 2` block of the picture, with its states, is a tile.
For a set `F` of states, a run is accepted with the A-, E- or Büchi condition when it takes a state
of `F` at every position, at some position or at infinitely many positions; for a family `𝓕` of
sets of states, it is accepted with the Muller condition when the set of the states it takes at
infinitely many positions belongs to `𝓕`. ω-pictures carry the topology of a subspace of the
product of the discrete topologies.

## Main definitions

* `Cslib.Decidability.OmegaPicture`: the ω-pictures over an alphabet, with their topology
  `Cslib.Decidability.OmegaPicture.instTopologicalSpace`.
* `Cslib.Decidability.TilingSystem`: tiling systems, and `TilingSystem.IsRun`, their runs.
* `TilingSystem.aLanguage`, `TilingSystem.eLanguage`, `TilingSystem.buchiLanguage` and
  `TilingSystem.mullerLanguage`: the languages a tiling system recognizes with the A-, E-, Büchi
  and Muller conditions.
* `Cslib.Decidability.IsARecognizable`, `Cslib.Decidability.IsERecognizable` and
  `Cslib.Decidability.IsBuchiRecognizable`: the languages some tiling system recognizes with
  these conditions.

## References

* [O. Finkel, *Highly Undecidable Problems about Recognizability by Tiling Systems*
  (Section 2, Definition 2.1 and the definitions before it, pp. 3–4; Section 4,
  p. 8)][finkel2008recognizability]
-/

public section

namespace Cslib.Decidability

/-- **ω-picture.** An ω-picture over the alphabet `α` labels every position of `ℕ × ℕ` with a letter
of `α` or the border letter `#`, written `none`: the positions `(i, 0)` and `(0, i)` carry `#`, and
every position `(i, j)` with `i ≥ 1` and `j ≥ 1` carries a letter of `α`. The source's alphabets
are finite; the definition does not use it.

Source: [O. Finkel, *Highly Undecidable Problems about Recognizability by Tiling Systems*
(Section 2, p. 3)][finkel2008recognizability]. -/
structure OmegaPicture (α : Type*) where
  /-- The label of each position; `none` is the border letter `#`. -/
  label : ℕ × ℕ → Option α
  /-- The positions `(i, 0)` and `(0, i)` carry the border letter. -/
  label_border : ∀ i, label (i, 0) = none ∧ label (0, i) = none
  /-- Every position `(i, j)` with `i ≥ 1` and `j ≥ 1` carries a letter of the alphabet. -/
  label_ne_none : ∀ i j, 1 ≤ i → 1 ≤ j → label (i, j) ≠ none

namespace OmegaPicture

/-- **Topology of ω-pictures.** ω-pictures carry the topology induced by their labels from the
product, over the positions `ℕ × ℕ`, of the discrete topology on the labels `Option α`: the
ω-pictures form a subspace of the space of all labellings of `ℕ × ℕ`, with the product of the
discrete topologies.

Source: [O. Finkel, *Highly Undecidable Problems about Recognizability by Tiling Systems*
(Section 4, p. 8)][finkel2008recognizability]. -/
instance instTopologicalSpace {α : Type*} : TopologicalSpace (OmegaPicture α) :=
  TopologicalSpace.induced label (@Pi.topologicalSpace (ℕ × ℕ) (fun _ => Option α) fun _ => ⊥)

end OmegaPicture

/-- **Tiling system.** A tiling system over the alphabet `α` with the finite set of states `Q` is
given by its finite set of tiles: each tile is a `2 × 2` block of pairs of a label, a letter of `α`
or the border letter `#` (written `none`), and a state, listed as the entries at its bottom-left,
bottom-right, top-left and top-right corners. The source's alphabets are finite; the definition
does not use it.

Source: [O. Finkel, *Highly Undecidable Problems about Recognizability by Tiling Systems*
(Section 2, p. 3)][finkel2008recognizability]. -/
structure TilingSystem (α Q : Type*) where
  /-- The states are finitely many. -/
  finite_state : Finite Q
  /-- The tiles, each listed as its bottom-left, bottom-right, top-left and top-right entries. -/
  tiles : Set ((Option α × Q) × (Option α × Q) × (Option α × Q) × (Option α × Q))
  /-- The tiles are finitely many. -/
  finite_tiles : tiles.Finite

namespace TilingSystem

variable {α Q : Type*}

/-- **Run of a tiling system.** A run of the tiling system `A` on the ω-picture `p` labels every
position with a state so that, for all `i` and `j`, the block with bottom row `(i, j)`,
`(i + 1, j)` and top row `(i, j + 1)`, `(i + 1, j + 1)`, with the labels of `p` and the states of
the run at these positions, is a tile of `A`.

Source: [O. Finkel, *Highly Undecidable Problems about Recognizability by Tiling Systems*
(Section 2, p. 4)][finkel2008recognizability]. -/
def IsRun (A : TilingSystem α Q) (p : OmegaPicture α) (ρ : ℕ × ℕ → Q) : Prop :=
  ∀ i j, ((p.label (i, j), ρ (i, j)), (p.label (i + 1, j), ρ (i + 1, j)),
    (p.label (i, j + 1), ρ (i, j + 1)), (p.label (i + 1, j + 1), ρ (i + 1, j + 1))) ∈ A.tiles

/-- **A-recognized language.** The language A-recognized by the tiling system `A` and the set `F`
of states is the set of ω-pictures with a run of `A` that takes a state of `F` at every position.

Source: [O. Finkel, *Highly Undecidable Problems about Recognizability by Tiling Systems*
(Section 2, Definition 2.1, p. 4)][finkel2008recognizability]. -/
def aLanguage (A : TilingSystem α Q) (F : Set Q) : Set (OmegaPicture α) :=
  {p | ∃ ρ, A.IsRun p ρ ∧ ∀ v, ρ v ∈ F}

/-- **E-recognized language.** The language E-recognized by the tiling system `A` and the set `F`
of states is the set of ω-pictures with a run of `A` that takes a state of `F` at some position.

Source: [O. Finkel, *Highly Undecidable Problems about Recognizability by Tiling Systems*
(Section 2, Definition 2.1, p. 4)][finkel2008recognizability]. -/
def eLanguage (A : TilingSystem α Q) (F : Set Q) : Set (OmegaPicture α) :=
  {p | ∃ ρ, A.IsRun p ρ ∧ ∃ v, ρ v ∈ F}

/-- **Büchi-recognized language.** The language Büchi-recognized by the tiling system `A` and the
set `F` of states is the set of ω-pictures with a run of `A` that takes a state of `F` at infinitely
many positions.

Source: [O. Finkel, *Highly Undecidable Problems about Recognizability by Tiling Systems*
(Section 2, Definition 2.1, p. 4)][finkel2008recognizability]. -/
def buchiLanguage (A : TilingSystem α Q) (F : Set Q) : Set (OmegaPicture α) :=
  {p | ∃ ρ, A.IsRun p ρ ∧ {v | ρ v ∈ F}.Infinite}

/-- **Muller-recognized language.** The language Muller-recognized by the tiling system `A` and the
family `𝓕` of sets of states is the set of ω-pictures with a run `ρ` of `A` such that the set of
the states that `ρ` takes at infinitely many positions belongs to `𝓕`.

Source: [O. Finkel, *Highly Undecidable Problems about Recognizability by Tiling Systems*
(Section 2, Definition 2.1, p. 4)][finkel2008recognizability]. -/
def mullerLanguage (A : TilingSystem α Q) (𝓕 : Set (Set Q)) : Set (OmegaPicture α) :=
  {p | ∃ ρ, A.IsRun p ρ ∧ {q | (ρ ⁻¹' {q}).Infinite} ∈ 𝓕}

/-- `ρ` is a run of `A` on `p` exactly when every `2 × 2` block of `p`, with the states of `ρ`, is a
tile of `A`. -/
theorem isRun_iff {A : TilingSystem α Q} {p : OmegaPicture α} {ρ : ℕ × ℕ → Q} :
    A.IsRun p ρ ↔ ∀ i j, ((p.label (i, j), ρ (i, j)), (p.label (i + 1, j), ρ (i + 1, j)),
      (p.label (i, j + 1), ρ (i, j + 1)),
      (p.label (i + 1, j + 1), ρ (i + 1, j + 1))) ∈ A.tiles :=
  Iff.rfl

/-- An ω-picture is A-recognized by `A` and `F` exactly when some run of `A` on it takes a state of
`F` at every position. -/
theorem mem_aLanguage_iff {A : TilingSystem α Q} {F : Set Q} {p : OmegaPicture α} :
    p ∈ A.aLanguage F ↔ ∃ ρ, A.IsRun p ρ ∧ ∀ v, ρ v ∈ F :=
  Iff.rfl

/-- An ω-picture is E-recognized by `A` and `F` exactly when some run of `A` on it takes a state of
`F` at some position. -/
theorem mem_eLanguage_iff {A : TilingSystem α Q} {F : Set Q} {p : OmegaPicture α} :
    p ∈ A.eLanguage F ↔ ∃ ρ, A.IsRun p ρ ∧ ∃ v, ρ v ∈ F :=
  Iff.rfl

/-- An ω-picture is Büchi-recognized by `A` and `F` exactly when some run of `A` on it takes a
state of `F` at infinitely many positions. -/
theorem mem_buchiLanguage_iff {A : TilingSystem α Q} {F : Set Q} {p : OmegaPicture α} :
    p ∈ A.buchiLanguage F ↔ ∃ ρ, A.IsRun p ρ ∧ {v | ρ v ∈ F}.Infinite :=
  Iff.rfl

/-- An ω-picture is Muller-recognized by `A` and `𝓕` exactly when some run of `A` on it has the
set of the states it takes at infinitely many positions in `𝓕`. -/
theorem mem_mullerLanguage_iff {A : TilingSystem α Q} {𝓕 : Set (Set Q)} {p : OmegaPicture α} :
    p ∈ A.mullerLanguage 𝓕 ↔ ∃ ρ, A.IsRun p ρ ∧ {q | (ρ ⁻¹' {q}).Infinite} ∈ 𝓕 :=
  Iff.rfl

end TilingSystem

variable {α : Type*}

/-- **A-recognizable language.** A language of ω-pictures over `α` is A-recognizable if some tiling
system `A`, whose states form a type in `Type`, and some set `F` of its states A-recognize it.

Source: [O. Finkel, *Highly Undecidable Problems about Recognizability by Tiling Systems*
(Section 2, Definition 2.1, p. 4)][finkel2008recognizability]. -/
def IsARecognizable (L : Set (OmegaPicture α)) : Prop :=
  ∃ (Q : Type) (A : TilingSystem α Q) (F : Set Q), A.aLanguage F = L

/-- **E-recognizable language.** A language of ω-pictures over `α` is E-recognizable if some tiling
system `A`, whose states form a type in `Type`, and some set `F` of its states E-recognize it.

Source: [O. Finkel, *Highly Undecidable Problems about Recognizability by Tiling Systems*
(Section 2, Definition 2.1, p. 4)][finkel2008recognizability]. -/
def IsERecognizable (L : Set (OmegaPicture α)) : Prop :=
  ∃ (Q : Type) (A : TilingSystem α Q) (F : Set Q), A.eLanguage F = L

/-- **Büchi-recognizable language.** A language of ω-pictures over `α` is Büchi-recognizable if some
tiling system `A`, whose states form a type in `Type`, and some set `F` of its states
Büchi-recognize it.

Source: [O. Finkel, *Highly Undecidable Problems about Recognizability by Tiling Systems*
(Section 2, Definition 2.1, p. 4)][finkel2008recognizability]. -/
def IsBuchiRecognizable (L : Set (OmegaPicture α)) : Prop :=
  ∃ (Q : Type) (A : TilingSystem α Q) (F : Set Q), A.buchiLanguage F = L

/-- A language of ω-pictures is A-recognizable exactly when some tiling system, with states in
`Type`, and some set of its states A-recognize it. -/
theorem isARecognizable_iff {L : Set (OmegaPicture α)} :
    IsARecognizable L ↔ ∃ (Q : Type) (A : TilingSystem α Q) (F : Set Q), A.aLanguage F = L :=
  Iff.rfl

/-- A language of ω-pictures is E-recognizable exactly when some tiling system, with states in
`Type`, and some set of its states E-recognize it. -/
theorem isERecognizable_iff {L : Set (OmegaPicture α)} :
    IsERecognizable L ↔ ∃ (Q : Type) (A : TilingSystem α Q) (F : Set Q), A.eLanguage F = L :=
  Iff.rfl

/-- A language of ω-pictures is Büchi-recognizable exactly when some tiling system, with states in
`Type`, and some set of its states Büchi-recognize it. -/
theorem isBuchiRecognizable_iff {L : Set (OmegaPicture α)} :
    IsBuchiRecognizable L ↔
      ∃ (Q : Type) (A : TilingSystem α Q) (F : Set Q), A.buchiLanguage F = L :=
  Iff.rfl

end Cslib.Decidability
