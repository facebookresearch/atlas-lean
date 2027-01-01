/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChromaticNumberK33FreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# SAT reduces to CHROMATIC NUMBER for K₃,₃-free graphs: tests

The map replaces a graph by a grid with a row of crossovers for each vertex and a column for each
edge. The grid of a triangle is a yes-instance and the grid of `K₄` is a no-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.ChromaticNumberK33FreeHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete ChromaticNumberK33Free
open GraphColoring (Graph)
open Cslib.Complexity Cslib.Complexity.Karp

-- One edge: two cells of 23 edges each, one with the edge that makes its ends equal and one with
-- the edge that makes them different, on `(11 * 2 + 1) * 2` vertices.
example : (grid 2 [(0, 1)]).1 = 46 ∧ (gridEdges 2 [(0, 1)]).length = 48 := by decide +kernel

example : (cellEdges (0, 1) 0).length = 24 ∧ (cellEdges (0, 1) 1).length = 24 ∧
    (cellEdges (0, 1) 2).length = 23 := by decide

-- The right end of a cell is the left end of the next cell in its row, and the top end the bottom
-- end of the next cell in its column.
example (D k i : ℕ) : vertex D k i (3, 1) = vertex D (k + 1) i (3, 0) ∧
    vertex D k i (11, 0) = vertex D k (i + 1) (0, 0) := ⟨rfl, rfl⟩

-- Every grid is a well-formed instance, also for edges outside the rows.
example : WellFormed (grid 2 [(0, 1), (5, 5)]) := wellFormed_grid _ _

theorem dec_grid_iff {R : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < R ∧ e.2 < R) :
    chromaticNumberK33FreeDec (bitEncode (grid R E)) = true ↔ ∃ f : ℕ → Fin 3, ColProper f E := by
  rw [← colorable_grid_iff hE]
  simp only [chromaticNumberK33FreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact and_iff_right (wellFormed_grid R E)

example : chromaticNumberK33FreeDec (bitEncode (grid 3 [(0, 1), (0, 2), (1, 2)])) = true :=
  (dec_grid_iff (by decide)).mpr
    ⟨fun v => if v = 0 then 0 else if v = 1 then 1 else 2, by simp [ColProper]⟩

example : chromaticNumberK33FreeDec
    (bitEncode (grid 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])) = false := by
  rw [Bool.eq_false_iff, Ne, dec_grid_iff (by decide)]
  rintro ⟨f, hf⟩
  have h : ∀ a b c d : Fin 3, ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by decide
  exact h (f 0) (f 1) (f 2) (f 3) (by simpa [ColProper] using hf)

-- SAT reduces to CHROMATIC NUMBER for `K₃,₃`-free graphs, so the problem is NP-hard.
example : NPHard chromaticNumberK33FreeDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_chromaticNumberK33Free

end CSLibExtTest.Complexity.NPComplete.ChromaticNumberK33FreeHardness
