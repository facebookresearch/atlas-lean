/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Clauses

/-!
# Local pins and seam clauses
-/

open MetaMathlibExt.Complexity.NPComplete
open MaximumAreaPolygonalization
open Clauses
open Bit

example (live neg : Bool) : (localList live neg).length = 43 := rfl

example : ∃ a, Models a (localList true true) ∧ a w = false ∧ a n = false ∧
    a e = true ∧ a s = false := by
  rw [model_iff, CubicTile.cell_iff]
  exact ⟨rfl, rfl⟩

example : ¬∃ a, Models a (localList false true) ∧ a w = false ∧ a n = false ∧
    a e = true ∧ a s = false := by
  rw [model_iff, CubicTile.cell_iff]
  decide

example : Sheet 2 3 [] (link (0, 2, s) (1, 2, n) false) :=
  .vertical 0 2 (by decide) (by decide) false

example : Sheet 2 3 [] (link (1, 0, e) (1, 1, w) true) :=
  .horizontal 1 0 (by decide) (by decide) true
