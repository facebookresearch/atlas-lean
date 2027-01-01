/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Combinatorics.DoubledEdgeWalks

/-!
# Tests for walks that traverse every edge at least twice

The walk `0, 1, 0` on two points traverses its one edge twice; the walk `0, 1, 2, 0, 1` on three
points traverses the edge `s(1, 2)` once, and a walk with a step that stays put is not doubled.
The walk `0, 1, 0, 1, 2, 1, 2` on three points is doubled, although it is not closed and traverses
each of its edges three times.
Exactly two walks of length `2` on two points are doubled and visit both points, `0, 1, 0` and
`1, 0, 1`, well within the bound `2² · 9 = 36`.
-/

@[expose] public section

open Finset MathlibExt.Combinatorics.DoubledWalk

namespace MathlibExtTest.Combinatorics.DoubledEdgeWalks

/-- The walk `0, 1, 0` traverses the edge `s(0, 1)` twice. -/
example : IsDoubledWalk (q := 1) (![0, 1, 0] : Fin 3 → Fin 2) := by decide

/-- The walk `0, 1, 0, 1, 2, 1, 2` is doubled: it is not closed, and it traverses each of its edges
three times. -/
example : IsDoubledWalk (q := 3) (![0, 1, 0, 1, 2, 1, 2] : Fin 7 → Fin 3) := by decide

/-- The walk `0, 1, 2, 0, 1` traverses the edge `s(1, 2)` only once. -/
example : ¬ IsDoubledWalk (q := 2) (![0, 1, 2, 0, 1] : Fin 5 → Fin 3) := by decide

/-- A walk with a step that stays put is not doubled, although its one edge occurs twice. -/
example : ¬ IsDoubledWalk (q := 1) (![0, 0, 0] : Fin 3 → Fin 2) := by decide

/-- Exactly two walks of length `2` on two points are doubled and visit both points. -/
example : (univ.filter fun w : Fin (2 * 1 + 1) → Fin 2 =>
    IsDoubledWalk w ∧ (univ.image w).card = 2).card = 2 := by decide

/-- The bound of `card_doubledWalks_le` for walks of length `2` on two points visiting both. -/
example : (univ.filter fun w : Fin (2 * 1 + 1) → Fin 2 =>
    IsDoubledWalk w ∧ (univ.image w).card = 2).card ≤ 36 :=
  (card_doubledWalks_le (V := Fin 2) 1 2).trans (by simp)

/-- A doubled walk of length `2` has at most one distinct edge, and so visits at most two points. -/
example (w : Fin (2 * 1 + 1) → Fin 2) (hw : IsDoubledWalk w) : (univ.image w).card ≤ 2 :=
  (card_image_le_card_edges_add_one w).trans (by
    have := card_edges_le_of_isDoubledWalk hw
    omega)

end MathlibExtTest.Combinatorics.DoubledEdgeWalks
