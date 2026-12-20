/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.WangTiles

/-!
# Recurring tiling below the diagonal

Definitions of an instance and its positivity predicate for triangular Wang tilings
with a designated tile in each row.
-/

public section

namespace Cslib.Decidability

universe u

/-- **Recurring tiling instance.** The data are a finite palette, a finite set of tiles
with one color from this palette on each of the four oriented edges, and a distinguished
member of the tile set. In particular the tile set is nonempty.

Source: [M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, *HyperLTL Satisfiability Is
Highly Undecidable, HyperCTL\* is Even Harder* (proofs of Lemma 3.3, p. 3:7, and Theorem
3.4, p. 3:9)][fortin2025hyperltl] (not read; unverified). -/
structure RecurringTilingInstance where
  /-- The palette of edge colors. -/
  Color : Type u
  /-- The palette is finite. -/
  finite : Finite Color
  /-- The available Wang tiles. -/
  tiles : Finset (WangTile Color)
  /-- The tile required in each row. -/
  designated : tiles

namespace RecurringTilingInstance

/-- **Recurring tiling below the diagonal.** An instance with a finite palette and a
finite set of Wang tiles containing a designated tile is positive if the cells $(i,j)$
with integer coordinates $0 \le j \le i$ admit a placement of these tiles such that
horizontally adjacent tiles agree on their east and west edges, vertically adjacent
tiles agree on their north and south edges, and each row $j$ contains the designated
tile in some column $i \ge j$. Columns increase eastward and rows northward. Only
neighbors within the region must match.

Source: [M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, *HyperLTL Satisfiability Is
Highly Undecidable, HyperCTL\* is Even Harder* (proofs of Lemma 3.3, p. 3:7, and Theorem
3.4, p. 3:9)][fortin2025hyperltl] (not read; unverified). -/
def IsPositive (I : RecurringTilingInstance) : Prop :=
  let D : Set (ℤ × ℤ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1}
  ∃ f : D → I.tiles, WangTile.IsValidOn f ∧
    ∀ j : ℕ, ∃ p : D, p.1.2 = j ∧ f p = I.designated

/- The regional matching and row recurrence conditions for positivity. -/
theorem isPositive_iff (I : RecurringTilingInstance) : I.IsPositive ↔
    let D : Set (ℤ × ℤ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1}
    ∃ f : D → I.tiles, WangTile.IsValidOn f ∧
      ∀ j : ℕ, ∃ p : D, p.1.2 = j ∧ f p = I.designated := Iff.rfl

end RecurringTilingInstance

end Cslib.Decidability
