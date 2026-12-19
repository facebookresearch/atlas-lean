/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Logic.Function.Iterate

/-!
# JIGSAW PUZZLE: definitions

The definitions that the statements of `WantedExt.Complexity.NPComplete.JigsawPuzzleWanted` use.

INSTANCE: `n` square jigsaw pieces, each edge of which carries a tab, a pocket, or nothing,
and a rectangular box. QUESTION: do the pieces fit together to fill the box?

Demaine and Demaine (Section 6, p. 10) study square jigsaw pieces whose four sides each carry a
tab, a pocket, or a flat (unaugmented) edge: matching tabs and pockets fit together, and flat
edges fit either each other or the boundary of a rectangular box. Their Theorem 5 (p. 10) relates
jigsaw puzzles on an `x × y` box to signed edge-matching puzzles, and their Corollary 2 (p. 10)
states that deciding whether `n` given jigsaw pieces assemble into a `√n × √n` square box is
NP-complete (via edge-matching puzzles and 3-partition). Since every square box is a rectangle,
the rectangular-box decision problem formalized here is NP-hard as well and belongs to NP; the
rectangular bar-gadget reduction from 3-COLOR in `Internal.JigsawPuzzleGadget` is newly derived
here rather than taken from the square-box reduction of the preprint.

An edge is a pair `(k, c)`: `k = 0` is an unaugmented (flat) edge, `k = 1` a tab of shape `c`,
`k = 2` a pocket of shape `c` (the shape of a flat edge is ignored). A piece is
`(top, right, bottom, left)`. Allowing quarter turns without reflections (`rotate` turns a piece
one quarter turn clockwise, moving its top edge to the right side, with `Fin 4` orientations in
`placed`) is a formalization convention fixed here rather than a claim of Section 6 of Demaine
and Demaine (which defines the tab/pocket/flat-edge matching model on squares without fixing an
explicit rotation/reflection rule in Section 6). The box has `h` rows and `w` columns; position
`(y, x)` is row `y` (top to bottom) and column `x` (left to right). A solution places every piece
exactly once (a bijection from positions to pieces) with a rotation, such that the two edges
along every common side of horizontally or vertically adjacent pieces fit (both flat, or a tab
and a pocket of the same shape), and every edge along the boundary of the box is flat. A bijection
exists only when `n = h w`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
[E. D. Demaine and M. L. Demaine, *Jigsaw Puzzles, Edge Matching, and Polyomino Packing:
Connections and Complexity* (authors' preprint, Section 6, Theorem 5 and Corollary 2,
p. 10)][demaine2007jigsaw_preprint]; published in Graphs and Combinatorics 23 (2007),
suppl. 1, 195-208, doi:10.1007/s00373-007-0713-4 (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.JigsawPuzzle

/-- An edge `(k, c)`: a pair of naturals, read as flat (`k = 0`), a tab of shape `c`
(`k = 1`), or a pocket of shape `c` (`k = 2`). The type also holds a tag `k ≥ 3`, which `Fits`
never matches, and a flat edge still carries a shape `c`, which `Fits` ignores; tags at most
`2` belong to `WellFormed`. -/
abbrev Edge := ℕ × ℕ

/-- A piece: its top, right, bottom and left edges. -/
abbrev Piece := Edge × Edge × Edge × Edge

/-- An instance: the pieces, the number of rows `h`, and the number of columns `w` of the
box. -/
abbrev JigsawPuzzleInstance := List Piece × ℕ × ℕ

/-- A quarter turn clockwise: the new top, right, bottom and left edges are the old left, top,
right and bottom edges. -/
def rotate (p : Piece) : Piece := (p.2.2.2, p.1, p.2.1, p.2.2.1)

/-- Two edges along a common side fit: both flat, or a tab and a pocket of the same shape. -/
def Fits (e e' : Edge) : Prop :=
  (e.1 = 0 ∧ e'.1 = 0) ∨ (e.1 = 1 ∧ e'.1 = 2 ∧ e.2 = e'.2) ∨ (e.1 = 2 ∧ e'.1 = 1 ∧ e.2 = e'.2)

/-- The piece at position `(y, x)`: piece `place (y, x)`, turned `turns (y, x)` quarter
turns. -/
def placed (i : JigsawPuzzleInstance) (place : Fin i.2.1 × Fin i.2.2 → Fin i.1.length)
    (turns : Fin i.2.1 × Fin i.2.2 → Fin 4) (q : Fin i.2.1 × Fin i.2.2) : Piece :=
  rotate^[turns q] (i.1.get (place q))

/-- Well-formedness of an instance: the box has positive height and width, and every edge is
flat, a tab, or a pocket (`k ≤ 2`). -/
def WellFormed (i : JigsawPuzzleInstance) : Prop :=
  0 < i.2.1 ∧ 0 < i.2.2 ∧ ∀ p ∈ i.1, p.1.1 ≤ 2 ∧ p.2.1.1 ≤ 2 ∧ p.2.2.1.1 ≤ 2 ∧ p.2.2.2.1 ≤ 2

/-- The pieces fill the box, each exactly once (`place` is a bijection), with rotations `turns`,
so that adjacent edges fit and every boundary edge is flat. -/
def JigsawPuzzleFeasible (i : JigsawPuzzleInstance) : Prop :=
  ∃ place : Fin i.2.1 × Fin i.2.2 → Fin i.1.length, Function.Bijective place ∧
    ∃ turns : Fin i.2.1 × Fin i.2.2 → Fin 4,
      (∀ (y : Fin i.2.1) (x x' : Fin i.2.2), (x' : ℕ) = (x : ℕ) + 1 →
        Fits (placed i place turns (y, x)).2.1 (placed i place turns (y, x')).2.2.2) ∧
      (∀ (y y' : Fin i.2.1) (x : Fin i.2.2), (y' : ℕ) = (y : ℕ) + 1 →
        Fits (placed i place turns (y, x)).2.2.1 (placed i place turns (y', x)).1) ∧
      (∀ q : Fin i.2.1 × Fin i.2.2, ((q.1 : ℕ) = 0 → (placed i place turns q).1.1 = 0) ∧
        ((q.1 : ℕ) + 1 = i.2.1 → (placed i place turns q).2.2.1.1 = 0) ∧
        ((q.2 : ℕ) = 0 → (placed i place turns q).2.2.2.1 = 0) ∧
        ((q.2 : ℕ) + 1 = i.2.2 → (placed i place turns q).2.1.1 = 0))

open Classical in
/-- JIGSAW PUZZLE as a decision problem over bitstrings. -/
noncomputable def jigsawPuzzleDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := JigsawPuzzleInstance) x with
  | some i => decide (WellFormed i ∧ JigsawPuzzleFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.JigsawPuzzle
