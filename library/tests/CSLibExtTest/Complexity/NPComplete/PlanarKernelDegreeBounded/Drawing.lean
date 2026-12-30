/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.Drawing

open MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded
open SimpleGraph.PlanarGrid

example : Tile.site 2 35 = (2424000,0) := (Tile.ports_at 2).2.2.2

example (m : ℕ → ℕ → ℕ) : place 0 1 (m 0 1) 1 ≠ place 0 0 (m 0 0) 35 := by
  intro eq
  exact Nat.one_ne_zero (place_inj m (by decide) (by decide) eq).2.1

example (m : ℕ → ℕ → ℕ) : Wire m (place 0 0 (m 0 0) 35) (place 0 1 (m 0 1) 1) := by
  simp only [place, (Tile.ports_at _).2.2.2, (Tile.ports_at _).2.1, Int.cast_zero,
    Int.cast_neg, Int.cast_ofNat, add_zero, ← sub_eq_add_neg]
  exact .horizontal 0 0
