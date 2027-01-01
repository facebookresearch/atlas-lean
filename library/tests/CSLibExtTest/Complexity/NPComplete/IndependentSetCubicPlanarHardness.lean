/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IndependentSetCubicPlanarHardness

/-! # Tests for the reduction to independent set on cubic planar graphs -/

open Cslib.Complexity MetaMathlibExt.Complexity.NPComplete.IndependentSetCubicPlanar

example : PolyManyOneRed Cslib.CookLevin.satDec independentSetCubicPlanarDec :=
  satDec_polyManyOneRed_independentSetCubicPlanar

-- The empty formula uses only the four corner graphs, each a copy of K₄.
example : (encodeGrid (parse [])).1 = 16 ∧ (encodeGrid (parse [])).2.2 = 4 := by decide

-- A literal may satisfy the row without either horizontal port. A plain crossing may not.
example : ok .tap false false true false = true ∧
    ok .cross false false true false = false := by decide

-- A positive occurrence and a negative occurrence in different rows cannot both use the same
-- variable as their only witness.
example : ¬ Sol 2 1 [true, false, false, true] := by
  rintro ⟨a, h⟩
  obtain ⟨x, hx, h₁, h₂⟩ := h 0 (by decide)
  obtain ⟨y, hy, h₃, h₄⟩ := h 1 (by decide)
  interval_cases x <;> interval_cases y <;> simp_all
