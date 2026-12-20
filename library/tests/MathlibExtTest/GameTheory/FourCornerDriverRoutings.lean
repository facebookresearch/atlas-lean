/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FourCornerDriverRoutings
import Mathlib.Tactic

/-! # Reroutes on the square

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 4.17, p. 97 (road costs and endpoints). The opposite-direction test, exact detour costs, profitable second-driver reroute and no-profitable-walk check are proved here. -/

open SimpleGraph MathlibExt.GameTheory.CornerRouting

private abbrev G := cycleGraph 4

private def abc : G.Walk 0 2 := Walk.cons (v := 1) (by decide) (.cons (by decide) .nil)
private def bad : G.Walk 1 3 := Walk.cons (v := 0) (by decide) (.cons (by decide) .nil)
private def bcd : G.Walk 1 3 := Walk.cons (v := 2) (by decide) (.cons (by decide) .nil)

-- The second driver's traversal of BA shares the undirected road AB with the first driver.
-- Repeatedly visiting it raises only the repeated driver's cost, not the opposing road tariff.
private def detour : G.Walk 0 2 := Walk.cons (v := 1) (by decide) (.cons (by decide) abc)

example : travel detour bad = 19 ∧ travel bad detour = 7 ∧ travel abc bad = 7 ∧
    detour.support = [0, 1, 0, 1, 2] := by decide

-- Exchanging the A midpoint for C saves three when the first driver uses ABC.
example : travel bad abc = travel bcd abc + 3 ∧ travel bcd abc = 4 := by decide

-- This equilibrium has no cheaper walk deviation, not merely no cheaper two-edge deviation.
example : (∀ r : G.Walk 0 2, travel abc bcd ≤ travel r bcd) ∧
    ∀ r : G.Walk 1 3, travel bcd abc ≤ travel r abc :=
  (pure_routings abc bcd).mpr ⟨Or.inl rfl, rfl⟩

-- Even with the second driver using its equilibrium route, the first cannot stably insert a loop.
example : ¬ ((∀ r : G.Walk 0 2, travel detour bcd ≤ travel r bcd) ∧
    ∀ r : G.Walk 1 3, travel bcd detour ≤ travel r detour) := by
  rw [pure_routings]; decide
