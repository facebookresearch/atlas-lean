/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.QuadrantTiling
public import CSLibExt.Computability.Decidability.WangTiles
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace Cslib.Decidability

open Filter QuadrantTilingWanted

variable {C : Type*} {m : ℕ}

/-- **Tiling with a fixed origin and an eventually constant left column.** Let $t$ list
$m+2$ oriented Wang tiles over a countable palette. A yes instance admits a map from
$\mathbb{N} \times \mathbb{N}$ to the set of tiles in the list. At every position the east
edge matches the west edge of the tile to the right, and the north edge matches the south
edge of the tile above. The tile at $(0,0)$ must be $t_0$. For some positive integer $k$,
the tile at $(0,k+j)$ must be $t_1$ for every natural number $j$.

Countability specifies the allowed palettes. The matching conditions only use color equality.

Source: M. Rybakov, "Superintuitionistic predicate logics of linear Kripke frames:
undecidability with two individual variables", *Annals of Pure and Applied Logic* 177(10),
2026, article 103811, doi:10.1016/j.apal.2026.103811, arXiv:2505.00531v2,
<https://arxiv.org/abs/2505.00531v2>, Section 3 and Section 7 of arXiv:2505.00531v2
(not read; unverified). -/
def HasEventuallyConstantColumnTiling [_colors : Countable C]
    (t : Fin (m + 2) → WangTile C) : Prop :=
  let T := (Set.finite_range t).toFinset
  ∃ f : ℕ × ℕ → T,
    (∀ i j, (f (i, j)).val.east = (f (i + 1, j)).val.west ∧
      (f (i, j)).val.north = (f (i, j + 1)).val.south) ∧
    (f (0, 0)).val = t 0 ∧ ∃ k : ℕ, 0 < k ∧ ∀ j, (f (0, k + j)).val = t 1

variable [Countable C] {t : Fin (m + 2) → WangTile C}

/-- For an enumeration of $m+2$ Wang tiles over a countable palette, the fixed-origin
tiling problem with an eventually constant left column has a solution exactly when the
nonnegative integer quadrant admits a valid regional placement from the same tile set,
with $t_0$ at the origin and $t_1$ at all sufficiently large heights in column zero. -/
theorem hasEventuallyConstantColumnTiling_iff_isValidOn :
    HasEventuallyConstantColumnTiling t ↔
      let T := (Set.finite_range t).toFinset
      let Q : Set (ℤ × ℤ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2}
      ∃ g : Q → T, WangTile.IsValidOn g ∧
        (g ⟨(0, 0), by simp [Q]⟩).val = t 0 ∧
        ∀ᶠ j : ℕ in atTop, (g ⟨(0, j), by simp [Q]⟩).val = t 1 := by
  let Q : Set (ℤ × ℤ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2}
  constructor
  · rintro ⟨f, h, h₀, k, _, hk⟩
    let g := fun z : Q => f (z.val.1.toNat, z.val.2.toNat)
    refine ⟨g, ⟨?_, ?_⟩, h₀, eventually_atTop.mpr ⟨k, ?_⟩⟩
    · intro p q hq
      have hp := p.property.2
      have hs : (p.val.2 + 1).toNat = p.val.2.toNat + 1 := by omega
      simpa [g, hq, hs] using (h p.val.1.toNat p.val.2.toNat).2
    · intro p q hq
      have hp := p.property.1
      have hs : (p.val.1 + 1).toNat = p.val.1.toNat + 1 := by omega
      simpa [g, hq, hs] using (h p.val.1.toNat p.val.2.toNat).1
    · intro j hj
      simpa [g, Nat.add_sub_of_le hj] using hk (j - k)
  · rintro ⟨g, ⟨hn, he⟩, h₀, hg⟩
    obtain ⟨k, hk⟩ := eventually_atTop.mp hg
    let pos := fun p : ℕ × ℕ => (⟨(p.1, p.2), by simp [Q]⟩ : Q)
    refine ⟨g ∘ pos, ?_, h₀, k + 1, Nat.succ_pos k, fun j => hk _ (by omega)⟩
    intro i j
    exact ⟨he (pos (i, j)) (pos (i + 1, j)) (by simp [pos, Prod.mk_add_mk]),
      hn (pos (i, j)) (pos (i, j + 1)) (by simp [pos, Prod.mk_add_mk])⟩

/-- A solution with the prescribed origin and constant tail for a list of $m+2$ Wang
tiles over a countable palette also solves the unrestricted quadrant problem for their
east-west and north-south matching relations. -/
theorem HasEventuallyConstantColumnTiling.hasQuadrantTiling
    (h : HasEventuallyConstantColumnTiling t) :
    let T := (Set.finite_range t).toFinset
    HasQuadrantTiling T {p | p.1.val.east = p.2.val.west}
      {p | p.1.val.north = p.2.val.south} := by
  obtain ⟨f, hadj, _⟩ := h
  exact ⟨f, hadj⟩

end Cslib.Decidability
