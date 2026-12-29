/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Set.Defs

public section

namespace Cslib.Logic

/-- **Grid tiling system.** A triple $(C, H, V)$ where $C$ is a finite, possibly empty type of
tiles and $H$ and $V$ are subsets of $C \times C$. A pair $(s,t)$ in $H$ allows $t$ directly to
the right of $s$; a pair $(s,t)$ in $V$ allows $t$ directly above $s$.

Source: [I. Pratt-Hartmann and L. Tendera, *The fluted fragment with transitive relations*
(arXiv:2006.11169v1, §4, opening definition of a tiling system, p. 28)][pratthartmann2022fluted]
(not read; unverified). -/
structure GridTilingSystem where
  /-- The type of tiles, which may be empty. -/
  tileTypes : Type*
  /-- The finite enumeration of the tile types. -/
  [fintypeTileTypes : Fintype tileTypes]
  /-- Allowed ordered pairs of tiles from left to right. -/
  horizontal : Set (tileTypes × tileTypes)
  /-- Allowed ordered pairs of tiles from bottom to top. -/
  vertical : Set (tileTypes × tileTypes)

attribute [instance] GridTilingSystem.fintypeTileTypes

end Cslib.Logic
