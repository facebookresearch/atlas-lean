/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import Mathlib.Tactic.NormNum

/-! # A drawing of the edgeless graph on two vertices -/

open MetaMathlibExt.FiveColor

namespace MathlibExtTest.Combinatorics.Graph.FiveColorDrawing

-- The edgeless graph on `Fin 2`, with vertex `i` drawn at `(i, 2 i)`.
noncomputable def D : Drawing (⊥ : SimpleGraph (Fin 2)) where
  point i := (((i : ℕ) : ℝ), 2 * ((i : ℕ) : ℝ))
  xinj i j h := by simpa [Fin.val_inj] using h
  meet a b _ _ h := by simp at h

example : D.x 1 = 1 := by simp [D, Drawing.x]

example : D.y 1 = 2 := by norm_num [D, Drawing.y]

-- The line through the two points has slope `2` and height `6` at abscissa `3`.
example : D.slope 0 1 = 2 := by norm_num [Drawing.slope, D, Drawing.x, Drawing.y]

example : D.height 0 1 3 = 6 := by norm_num [Drawing.height, Drawing.slope, D, Drawing.x, Drawing.y]

example : Span D 0 1 (1 / 2) := by norm_num [Span, D, Drawing.x]

example : ¬Span D 0 1 2 := by norm_num [Span, D, Drawing.x]

example : tick ((1 : ℕ) < 2) = 1 := by simp [tick]

example : tick ((2 : ℕ) < 1) = 0 := by simp [tick]

-- The vertical ray above `(1/2, 0)` meets the edge from `0` to `1` once, with sign `+1`.
example : rayEdge D 0 1 (1 / 2) 0 = 1 := by
  norm_num [rayEdge, tick, Drawing.height, Drawing.slope, D, Drawing.x, Drawing.y]

-- Vertex `1` lies on the line through both points, not above it.
example : cut D 0 1 0 1 1 = 0 := by
  norm_num [cut, tick, Drawing.height, Drawing.slope, D, Drawing.x, Drawing.y]

end MathlibExtTest.Combinatorics.Graph.FiveColorDrawing
