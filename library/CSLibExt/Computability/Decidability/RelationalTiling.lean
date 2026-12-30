/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.QuadrantTiling
public import CSLibExt.Computability.Decidability.WangTiles

/-!
# Tilability of relational structures

A `WangTile ℕ` names a unary predicate by its four natural numbers in north, east,
south, west order. The two binary symbols have separate interpretations `H` and `V`.
The expansion adds just the predicates indexed by the chosen finite set of tiles.
-/

@[expose] public section

namespace Cslib.Decidability.WangTile

open Cslib.QuadrantTilingWanted

/-- **Tilability by a finite nonempty set of tiles.** On a nonempty domain `A`, keep
`H` and `V` fixed and interpret one unary predicate for each tile in `T` so that each
point satisfies exactly one of them. On every `H`-edge the first tile's right color
must equal the second tile's left color, and on every `V`-edge the first tile's top
color must equal the second tile's bottom color. The two nonemptiness arguments
restrict the domain of the definition and are unnecessary for the matching conditions.

Source: J. Kontinen, A. Kuusisto and J. Virtema, "Decidability of Predicate Logics with Team
Semantics", MFCS 2016, doi:10.4230/LIPIcs.MFCS.2016.60; arXiv:1410.5037v2, Section 4,
definitions of tile types and tilability preceding Theorem 10, pp. 8–9 (not read; unverified). -/
def IsTilable {A : Type*} [_hA : Nonempty A] (T : Finset (WangTile ℕ)) (_hT : T.Nonempty)
    (H V : A → A → Prop) : Prop :=
  ∃ P : T → Set A, (∀ a, ∃! t : T, a ∈ P t) ∧
    ∀ a b t s, a ∈ P t → b ∈ P s →
      (H a b → t.val.east = s.val.west) ∧ (V a b → t.val.north = s.val.south)

variable (T : Finset (WangTile ℕ)) (hT : T.Nonempty)

/-- **Tile assignments.** A nonempty structure is tilable by a finite nonempty set `T`
exactly when some assignment of a tile in `T` to each point matches the east and west
colors along `H` and the north and south colors along `V`. -/
theorem isTilable_iff {A : Type*} [Nonempty A] (H V : A → A → Prop) :
    IsTilable T hT H V ↔ ∃ f : A → T, ∀ a b,
      (H a b → (f a).val.east = (f b).val.west) ∧
      (V a b → (f a).val.north = (f b).val.south) := by
  constructor
  · rintro ⟨P, unique, edges⟩
    exact ⟨fun a => (unique a).choose, fun a b =>
      edges a b _ _ (unique a).choose_spec.1 (unique b).choose_spec.1⟩
  · rintro ⟨f, edges⟩
    refine ⟨fun t => {a | f a = t}, fun a => existsUnique_eq', ?_⟩
    rintro a b t s rfl rfl
    exact edges a b

/-- **Regions of the integer lattice.** With right and up steps as the relations, a
nonempty region is tilable by a finite nonempty set `T` exactly when it admits a valid
placement from `T` on its internal edges. -/
theorem isTilable_region_iff (R : Set (ℤ × ℤ)) [Nonempty R] :
    IsTilable T hT (fun p q : R => q.val = p.val + (1, 0))
      (fun p q => q.val = p.val + (0, 1)) ↔ ∃ f : R → T, IsValidOn f := by
  rw [isTilable_iff]
  exact exists_congr fun _ =>
    ⟨fun h => ⟨fun p q => (h p q).2, fun p q => (h p q).1⟩,
      fun h p q => ⟨h.2 p q, h.1 p q⟩⟩

/-- **The natural quadrant.** For a finite nonempty tile set `T`, the quadrant with
right and up steps is tilable exactly when it has a quadrant tiling with east to west
matches horizontally and north to south matches vertically. -/
theorem isTilable_quadrant_iff :
    IsTilable T hT (fun p q : ℕ × ℕ => q = (p.1 + 1, p.2))
      (fun p q => q = (p.1, p.2 + 1)) ↔
    HasQuadrantTiling T {p | p.1.val.east = p.2.val.west}
      {p | p.1.val.north = p.2.val.south} := by
  rw [isTilable_iff]
  refine exists_congr fun f => ⟨?_, ?_⟩
  · exact fun h i j => ⟨(h (i, j) _).1 rfl, (h (i, j) _).2 rfl⟩
  · rintro h ⟨i, j⟩ q
    constructor
    · rintro rfl
      exact (h i j).1
    · rintro rfl
      exact (h i j).2

end Cslib.Decidability.WangTile
