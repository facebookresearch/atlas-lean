/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphSquareRootDefs

namespace MetaMathlibExt.Complexity.NPComplete.GraphSquareRoot

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : GraphSquareRootInstance) :
    graphSquareRootDec (bitEncode i) = true ↔ WellFormed i ∧ GraphSquareRootFeasible i := by
  simp [graphSquareRootDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : GraphSquareRootInstance := (3, [(0, 1), (1, 2), (0, 2)])

/-- The path `0 - 1 - 2`. -/
private abbrev path3 : GraphSquareRootInstance := (3, [(0, 1), (1, 2)])

/-- The triangle with its first edge listed twice. -/
private abbrev triangleRepeated : GraphSquareRootInstance :=
  (3, [(0, 1), (0, 1), (1, 2), (0, 2)])

/-- The triangle is well formed. -/
example : WellFormed triangle := by unfold WellFormed; decide

/-- The path is well formed. -/
example : WellFormed path3 := by unfold WellFormed; decide

/-- The graph of an instance is symmetric: the edge `(0, 1)` makes `1` adjacent to `0`. -/
example : (Graph path3).Adj 1 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The square of the path `0 - 1 - 2` is the triangle: `0` and `2` share the neighbour `1`. -/
private theorem path3_square : (Graph path3).square = Graph triangle := by
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [SimpleGraph.square_adj, Graph, Cslib.Complexity.Karp.edgeGraph, Fin.exists_fin_succ]

/-- The triangle is feasible: it is the square of the path `0 - 1 - 2`. -/
private theorem triangle_feasible : GraphSquareRootFeasible triangle := ⟨_, path3_square⟩

/-- The path `0 - 1 - 2` has no square root. A root `H` lies inside its square, so it has no edge
`0 - 2`; then `0 - 1` and `1 - 2` must both be edges of `H` (no other vertex can join them), and
their common neighbour `1` puts `0 - 2` in the square. -/
private theorem path3_not_feasible : ¬ GraphSquareRootFeasible path3 := by
  rintro ⟨H, hH⟩
  have hadj : ∀ u v, H.square.Adj u v ↔ (Graph path3).Adj u v := fun u v => by rw [hH]
  have h02 : ¬ H.Adj 0 2 := fun h => by
    have := (hadj 0 2).1 ⟨by decide, Or.inl h⟩
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at this
  have h01 : H.Adj 0 1 := by
    obtain ⟨-, h | ⟨w, h0w, hw1⟩⟩ :=
      (hadj 0 1).2 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    · exact h
    · fin_cases w
      · exact (H.ne_of_adj h0w rfl).elim
      · exact (H.ne_of_adj hw1 rfl).elim
      · exact absurd h0w h02
  have h12 : H.Adj 1 2 := by
    obtain ⟨-, h | ⟨w, h1w, hw2⟩⟩ :=
      (hadj 1 2).2 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    · exact h
    · fin_cases w
      · exact absurd hw2 h02
      · exact (H.ne_of_adj h1w rfl).elim
      · exact (H.ne_of_adj hw2 rfl).elim
  have := (hadj 0 2).1 ⟨by decide, Or.inr ⟨1, h01, h12⟩⟩
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at this

/-- Every graph with no edge is its own square root. -/
example (n : ℕ) : GraphSquareRootFeasible (n, []) :=
  ⟨⊥, by ext u v; simp [Graph, Cslib.Complexity.Karp.edgeGraph]⟩

/-- The decision problem accepts the encoding of the triangle. -/
example : graphSquareRootDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle := by unfold WellFormed; decide
  simp [graphSquareRootDec, bitDecode_bitEncode, hw, triangle_feasible]

/-- It rejects the encoding of the path `0 - 1 - 2`, a well-formed graph with no square root. -/
example : graphSquareRootDec (bitEncode path3) = false := by
  simp [graphSquareRootDec, bitDecode_bitEncode, path3_not_feasible]

/-- It rejects a malformed encoding of a feasible graph: the triangle with an edge listed twice
has the same graph as the triangle, and only well formedness rejects it. -/
example : GraphSquareRootFeasible triangleRepeated ∧
    graphSquareRootDec (bitEncode triangleRepeated) = false := by
  have hw : ¬ WellFormed triangleRepeated := by unfold WellFormed; decide
  refine ⟨⟨Graph path3, ?_⟩, by simp [graphSquareRootDec, bitDecode_bitEncode, hw]⟩
  rw [path3_square]
  ext u v
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Malformed: an edge listed in both directions. -/
example : ¬ WellFormed (3, [(0, 1), (1, 0)]) := by unfold WellFormed; decide

/-- Malformed: a loop. -/
example : ¬ WellFormed (3, [(1, 1)]) := by unfold WellFormed; decide

/-- Malformed: an endpoint `3` outside `{0, 1, 2}`. -/
example : ¬ WellFormed (3, [(0, 3)]) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : graphSquareRootDec [true] = false := by
  have h : bitDecode (α := GraphSquareRootInstance) [true] = none := rfl
  simp [graphSquareRootDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphSquareRoot
