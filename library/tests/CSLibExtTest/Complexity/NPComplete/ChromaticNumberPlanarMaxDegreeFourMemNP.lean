/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFourMemNP

/-! # Tests for the planar colouring certificate and small drawings of planar graphs -/

open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance)
open MetaMathlibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFour

example : chromaticNumberPlanarMaxDegreeFourDec ∈ Cslib.Complexity.NP :=
  chromaticNumberPlanarMaxDegreeFour_mem_NP

private def edge : GraphColoringInstance := (3, [(0, 1)], 2)
private def edgeDrawing : List Arc := [((0, 0, 0), (1, 1, 0), 0), ((1, 1, 0), (0, 0, 0), 0)]

-- A proper two-colouring, with no record needed for the isolated vertex.
example : check (edge, [0, 1], edgeDrawing) = true := by decide
example : check (edge, [0, 0], edgeDrawing) = false := by decide
example : check (edge, [0, 1], []) = false := by decide

-- A colour may not reach the bound, and an edge may not be listed twice or have an end that is
-- not a vertex.
example : check (edge, [0, 2], edgeDrawing) = false := by decide
example : check ((3, [(0, 1), (0, 1)], 2), [0, 1], edgeDrawing) = false := by decide
example : check ((1, [(0, 1)], 1), [0], edgeDrawing) = false := by decide

-- The colour bound is positive and may not exceed the number of vertices.
example : test ((2, [], 0), []) = false := by decide
example : test ((2, [], 3), []) = false := by decide
example : test ((2, [], 2), []) = true := by decide

-- A port may not be reused at the same vertex, and port four is out of range.
example : test ((3, [], 2), [((0, 0, 0), (1, 1, 0), 0), ((0, 0, 0), (2, 0, 1), 0)]) =
    false := by decide
example : test ((2, [], 1), [((0, 0, 0), (1, 1, 0), 4)]) = false := by decide

-- A proper crossing and an overlap are both forbidden. Collinear edges may touch at a vertex.
example : test ((4, [], 1), [((0, 0, 0), (1, 2, 2), 0), ((2, 0, 2), (3, 2, 0), 0)]) =
    false := by decide
example : test ((4, [], 1), [((0, 1, 0), (1, 1, 3), 0), ((2, 1, 1), (3, 1, 4), 0)]) =
    false := by decide
example : test ((3, [], 1), [((0, 1, 0), (1, 1, 1), 0), ((1, 1, 1), (2, 1, 2), 0)]) =
    true := by decide

section PlanarDrawing

open PlanarDrawing

-- A counterclockwise, a clockwise and a flat triangle.
example : 0 < turn (0, 0) (1, 0) (0, 1) := by norm_num [turn, Cslib.Algorithms.Lean.Geometry.cross]
example : turn (0, 0) (0, 1) (1, 0) < 0 := by norm_num [turn, Cslib.Algorithms.Lean.Geometry.cross]
example : turn (0, 0) (1, 1) (2, 2) = 0 := by norm_num [turn, Cslib.Algorithms.Lean.Geometry.cross]

example : DrawnTriangulation.drawingBound 0 = 1 := by decide
example : DrawnTriangulation.drawingBound 1 = 3 := by decide

/-- One edge drawn from the origin to `(1, 0)`. -/
private theorem edge_planar : (⊤ : SimpleGraph (Fin 2)).IsPlanar := by
  refine Or.inr ⟨fun v => (v.val, 0), fun u v h => Fin.ext (by simpa using h),
    fun u v h => ?_, fun u v w z h1 h2 hne => (hne ?_).elim⟩
  · simpa [Fin.val_inj] using h.ne
  · have h1 := h1.ne
    have h2 := h2.ne
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

-- The bound counts three vertices more than the graph has. The empty graph is allowed.
example (H : SimpleGraph Empty) (hH : H.IsPlanar) : ∃ f : Empty → ℕ × ℕ, Function.Injective f :=
  (exists_nat_drawing H hH).imp fun _ h => h.1
example : ∃ f : Fin 2 → ℕ × ℕ, Function.Injective f ∧
    ∀ v, (f v).1 ≤ DrawnTriangulation.drawingBound 5 ∧
      (f v).2 ≤ DrawnTriangulation.drawingBound 5 :=
  (exists_nat_drawing _ edge_planar).imp fun _ h => ⟨h.1, h.2.2⟩

end PlanarDrawing
