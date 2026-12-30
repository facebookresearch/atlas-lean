/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.GridTilingSystem

/-!
# Tilings of the natural-number grid

A tiling of $\mathbb N^2$ for a grid tiling system $(C, H, V)$: a function from $\mathbb N^2$ to
the tile types $C$ that respects the horizontal constraints $H$ and the vertical constraints $V$
at every grid point.

## References

* [I. Pratt-Hartmann and L. Tendera, *The fluted fragment with transitive
  relations*][pratthartmann2022fluted]
-/

public section

namespace Cslib.Logic

/-- **Tiling of the natural-number grid.** Let $\mathcal C = (C, H, V)$ be a grid tiling system
`S`, with $C$ its finite, possibly empty type of tile types `S.tileTypes`, $H$ its horizontal
constraints `S.horizontal` and $V$ its vertical constraints `S.vertical`, and let
$\mathbb N = \{0, 1, 2, \ldots\}$. A function $f : \mathbb N^2 \to C$, which assigns one tile
type to each grid point, is a tiling of $\mathbb N^2$ for $\mathcal C$ when, for every
$x, y \in \mathbb N$, $(f(x, y), f(x + 1, y)) \in H$ and $(f(x, y), f(x, y + 1)) \in V$.

Source: [I. Pratt-Hartmann and L. Tendera, *The fluted fragment with transitive relations*
(arXiv:2006.11169v1, §4, opening definition of a tiling of the natural-number grid,
p. 28)][pratthartmann2022fluted], published in Ann. Pure Appl. Logic 173(1) (2022), article
103042 (not read; unverified). -/
def GridTilingSystem.IsNatGridTiling (S : GridTilingSystem) (f : ℕ × ℕ → S.tileTypes) :
    Prop :=
  ∀ x y : ℕ, (f (x, y), f (x + 1, y)) ∈ S.horizontal ∧ (f (x, y), f (x, y + 1)) ∈ S.vertical

/-- **Unfolding a tiling of the natural-number grid.** Let $\mathcal C = (C, H, V)$ be a grid
tiling system `S` and let $f : \mathbb N^2 \to C$. Then $f$ is a tiling of $\mathbb N^2$ for
$\mathcal C$ if and only if $(f(x, y), f(x + 1, y)) \in H$ and $(f(x, y), f(x, y + 1)) \in V$ for
all $x, y \in \mathbb N$.

Source: derived here. -/
theorem GridTilingSystem.isNatGridTiling_iff (S : GridTilingSystem) (f : ℕ × ℕ → S.tileTypes) :
    S.IsNatGridTiling f ↔
      ∀ x y : ℕ, (f (x, y), f (x + 1, y)) ∈ S.horizontal ∧ (f (x, y), f (x, y + 1)) ∈ S.vertical :=
  Iff.rfl

end Cslib.Logic
