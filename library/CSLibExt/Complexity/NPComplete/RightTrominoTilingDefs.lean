/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Data.List.Perm.Basic

/-!
# TILING A REGION WITH RIGHT TROMINOES: definitions

The definitions of `WantedExt.Complexity.NPComplete.RightTrominoTilingWanted`, moved here so that
proofs in `CSLibExt` can import them.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.RightTrominoTiling

/-- An instance: the cells `(x, y)` of the region. -/
abbrev RightTrominoTilingInstance := List (ℕ × ℕ)

/-- Well-formedness of an instance: the cells are distinct, so the list is a set of cells. -/
def WellFormed (i : RightTrominoTilingInstance) : Prop :=
  i.Nodup

/-- The four cells of the `2 × 2` block whose lower left cell is `p`. -/
def blockCells (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  [(p.1, p.2), (p.1 + 1, p.2), (p.1, p.2 + 1), (p.1 + 1, p.2 + 1)]

/-- The three cells of the right tromino in rotation `o`, in the `2 × 2` block at `p`: the
block without its cell number `o`. -/
def trominoCells (o : Fin 4) (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  (blockCells p).eraseIdx o

/-- The region is tiled by right trominoes: some list of placed trominoes (a rotation and a
block position each) covers every cell of the region exactly once and nothing else, i.e. the
cells of the tiles, counted with multiplicity, are a permutation of the region's cells. -/
def RightTrominoTilingFeasible (i : RightTrominoTilingInstance) : Prop :=
  ∃ tiles : List (Fin 4 × (ℕ × ℕ)), (tiles.flatMap fun t => trominoCells t.1 t.2).Perm i

open Classical in
/-- TILING A REGION WITH RIGHT TROMINOES as a decision problem over bitstrings. -/
noncomputable def rightTrominoTilingDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := RightTrominoTilingInstance) x with
  | some i => decide (WellFormed i ∧ RightTrominoTilingFeasible i)
  | none => false

/-- **Well-formed instances, unfolded.** An instance of TILING A REGION WITH RIGHT TROMINOES is well
formed exactly when its list of cells has no repeated cell.

Source: derived here. -/
theorem wellFormed_iff (i : RightTrominoTilingInstance) : WellFormed i ↔ i.Nodup := by
  unfold WellFormed
  exact Iff.rfl

/-- **The cells of a block, unfolded.** The `2 × 2` block whose lower left cell is $(x, y)$ consists
of the cells $(x, y)$, $(x + 1, y)$, $(x, y + 1)$ and $(x + 1, y + 1)$, in this order.

Source: derived here. -/
theorem blockCells_eq (p : ℕ × ℕ) :
    blockCells p = [(p.1, p.2), (p.1 + 1, p.2), (p.1, p.2 + 1), (p.1 + 1, p.2 + 1)] := by
  unfold blockCells
  rfl

/-- **The cells of a right tromino, unfolded.** The right tromino in rotation $o$ at the block with
lower left cell $p$ consists of the cells of that block without the cell in position $o$.

Source: derived here. -/
theorem trominoCells_eq (o : Fin 4) (p : ℕ × ℕ) : trominoCells o p = (blockCells p).eraseIdx o := by
  unfold trominoCells
  rfl

/-- **Feasible instances, unfolded.** A region can be tiled by right trominoes exactly when some
list of placed right trominoes has cells, counted with multiplicity, forming a permutation of the
cells of the region.

Source: derived here. -/
theorem rightTrominoTilingFeasible_iff (i : RightTrominoTilingInstance) :
    RightTrominoTilingFeasible i ↔
      ∃ tiles : List (Fin 4 × (ℕ × ℕ)), (tiles.flatMap fun t => trominoCells t.1 t.2).Perm i := by
  unfold RightTrominoTilingFeasible
  exact Iff.rfl

/-- **The decision problem, unfolded.** TILING A REGION WITH RIGHT TROMINOES accepts a bitstring
$x$ exactly when $x$ decodes, under the canonical bitstring encoding, to an instance that is well
formed and feasible.

Source: derived here. -/
theorem rightTrominoTilingDec_eq_true_iff (x : List Bool) :
    rightTrominoTilingDec x = true ↔
      ∃ i, MetaMathlibExt.BitstringEncoding.bitDecode (α := RightTrominoTilingInstance) x = some i ∧
        WellFormed i ∧ RightTrominoTilingFeasible i := by
  unfold rightTrominoTilingDec
  cases MetaMathlibExt.BitstringEncoding.bitDecode (α := RightTrominoTilingInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.RightTrominoTiling
