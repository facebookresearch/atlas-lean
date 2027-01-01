/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
public import CSLibExt.Complexity.NPComplete.CubicTile.LogicCell
import MathlibExt.Data.List.ToChunksUniform

/-!
# A rectangular array of clause tests

A column carries a truth value from north to south. A row accumulates
a disjunction from west to east. The crossing consists of three XOR
gates built from NAND, followed by two NAND gates with signed inputs.
The two bits for each slot are those in the padded dense encoding.
Adjacent cells use the same bit on their shared boundary.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Cells

open Cslib.Complexity.DenseSAT
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid
open Construction PadDense

/-- Unary width and height followed by the mask with two bits per cell. -/
def encode (m n : ℕ) (b : List Bool) :=
  List.replicate n true ++ false :: (List.replicate m true ++ false :: b)

/-- Replace an empty padded word with a single positive literal. -/
def normalize (b : List Bool) : List Bool :=
  if b.isEmpty then encode 1 1 [true, false] else b

private theorem oneCell : CubicTile.GridSat 1 1 [true, false] := by
  refine ⟨fun _ j => decide (0 < j), fun _ _ => true, ?_⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  refine ⟨rfl, rfl, ?_⟩
  intro j hj
  obtain rfl : j = 0 := by omega
  exact (CubicTile.cell_iff _ _ _ _ _ _).mpr ⟨rfl, rfl⟩

/-- Every dense input, including one decoding to no clauses, gives a
positive-size rectangle after padding and normalization. The mask has
two bits per slot and the array is solvable exactly for yes inputs. -/
theorem of_word (w : List Bool) : ∃ m n b, 0 < m ∧ 0 < n ∧
    normalize (padDense w) = encode m n b ∧ b.length = m * (2 * n) ∧
    (CubicTile.GridSat m n b ↔ SAT w) := by
  cases h : (decodeCNF w).isEmpty
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length h
    refine ⟨_, _, _, hm, hn, ?_, ?_, CubicTile.gridSat_paddedBits_iff
      (decodeCNF_clause_length_le w)⟩
    · simp [padDense, h, normalize, encode]
    · rw [paddedBits, Nat.mul_comm (decodeCNF w).length]
      exact List.length_flatMap_of_const_length _ _ fun c hc =>
        length_padClause (decodeCNF_clause_length_le w c hc)
  · have hsat : SAT w := by
      exact ⟨[], by simp [cnfSat, List.isEmpty_iff.mp h]⟩
    exact ⟨1, 1, [true, false], by decide, by decide, by simp [normalize, padDense, h],
      rfl, iff_of_true oneCell hsat⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Cells
