/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Logics.NaturalNumberGridTiling
import CSLibExt.Computability.Decidability.QuadrantTiling
import Mathlib.Data.Fintype.Card

namespace Cslib.Logic.NaturalNumberGridTilingTest

open Cslib.Logic

-- A one-tile system allowing every pair: the constant function is a tiling of `ℕ²`.
example : (GridTilingSystem.mk Unit Set.univ Set.univ).IsNatGridTiling fun _ => () :=
  fun _ _ => ⟨trivial, trivial⟩

-- With no horizontal pair allowed, no function is a tiling of `ℕ²`.
example (C : Type) [Fintype C] (V : Set (C × C)) (f : ℕ × ℕ → C) :
    ¬ (GridTilingSystem.mk C ∅ V).IsNatGridTiling f :=
  fun h => (h 0 0).1

-- The constraints bind only adjacent points: a tiling by two alternating columns, where `H`
-- allows exactly the pairs `(false, true)` and `(true, false)` and `V` allows equal pairs.
example :
    (GridTilingSystem.mk Bool {p | p.1 ≠ p.2} {p | p.1 = p.2}).IsNatGridTiling
      fun p => decide (p.1 % 2 = 1) := by
  intro x y
  refine ⟨?_, rfl⟩
  show decide (x % 2 = 1) ≠ decide ((x + 1) % 2 = 1)
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, Nat.add_mod]

-- Some tiling of `ℕ²` exists exactly when the quadrant tiling instance `(C, H, V)` is solvable.
example (S : GridTilingSystem) :
    (∃ f, S.IsNatGridTiling f) ↔
      Cslib.QuadrantTilingWanted.HasQuadrantTiling S.tileTypes S.horizontal S.vertical :=
  Iff.rfl

end Cslib.Logic.NaturalNumberGridTilingTest
