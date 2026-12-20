/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# YIN-YANG: definitions

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.YinYangWanted` use, moved here from that module so that their
proofs can import them from `CSLibExt`.

INSTANCE: a rectangular grid whose cells each hold a black circle, a white circle, or nothing.
QUESTION: can every empty cell be given a black or a white circle so that the circles of each
color form a single orthogonally connected group and no `2 × 2` square holds four circles of the
same color?

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.YinYang

/-- An instance: the width `w` and the rows of cell entries (`h` rows of `w` entries), `0` for
an empty cell, `1` for a black circle and `2` for a white circle. -/
abbrev YinYangInstance := ℕ × List (List ℕ)

/-- A cell `(row, column)` of the grid. -/
abbrev Cell (i : YinYangInstance) := Fin i.2.length × Fin i.1

/-- Orthogonal adjacency of cells: the grid graph, the box product of two path graphs. -/
abbrev gridGraph (i : YinYangInstance) : SimpleGraph (Cell i) :=
  SimpleGraph.pathGraph i.2.length □ SimpleGraph.pathGraph i.1

/-- The entry of a cell. -/
def entry (i : YinYangInstance) (u : Cell i) : ℕ :=
  (i.2.getD u.1 []).getD u.2 0

/-- Well-formedness of an instance: every row has `w` entries, each `0`, `1` or `2`. -/
def WellFormed (i : YinYangInstance) : Prop :=
  ∀ row ∈ i.2, row.length = i.1 ∧ ∀ e ∈ row, e ≤ 2

/-- The puzzle has a solution: a coloring `black` of the cells (`true` for black) that keeps
the given circles, in which both colors occur, whose black cells and whose white cells each
induce a connected subgraph of the grid, and with no `2 × 2` square of four cells of one color
(the square with top left cell `u` consists of `u` and its neighbors below, to the right, and
diagonally below right). -/
def YinYangFeasible (i : YinYangInstance) : Prop :=
  ∃ black : Cell i → Bool,
    (∀ u, entry i u = 1 → black u = true) ∧ (∀ u, entry i u = 2 → black u = false) ∧
    ((gridGraph i).induce {u | black u = true}).Connected ∧
    ((gridGraph i).induce {u | black u = false}).Connected ∧
    ∀ u : Cell i, ∀ (h₁ : (u.1 : ℕ) + 1 < i.2.length) (h₂ : (u.2 : ℕ) + 1 < i.1),
      ¬ (black (⟨u.1 + 1, h₁⟩, u.2) = black u ∧ black (u.1, ⟨u.2 + 1, h₂⟩) = black u ∧
        black (⟨u.1 + 1, h₁⟩, ⟨u.2 + 1, h₂⟩) = black u)

open Classical in
/-- YIN-YANG as a decision problem over bitstrings. -/
noncomputable def yinYangDec : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := YinYangInstance) x with
  | some i => decide (WellFormed i ∧ YinYangFeasible i)
  | none => false

/-- **Entries, unfolded.** For an instance $i = (w, R)$ of YIN-YANG and a cell $u = (r, c)$ of its
grid, `entry i u` is the entry in position $c$ of the row in position $r$ of $R$, and $0$ when that
row has no entry in position $c$.

Source: derived here. -/
theorem entry_eq_getD (i : YinYangInstance) (u : Cell i) :
    entry i u = (i.2.getD u.1 []).getD u.2 0 := by
  unfold entry
  rfl

/-- **Well-formed instances, unfolded.** An instance $(w, R)$ of YIN-YANG is well formed exactly
when every row of $R$ has $w$ entries and every entry of every row is at most $2$.

Source: derived here. -/
theorem wellFormed_iff (i : YinYangInstance) :
    WellFormed i ↔ ∀ row ∈ i.2, row.length = i.1 ∧ ∀ e ∈ row, e ≤ 2 := by
  unfold WellFormed
  exact Iff.rfl

/-- **Feasible instances, unfolded.** An instance $i$ of YIN-YANG is feasible exactly when some
coloring of the cells of its grid keeps the given black and white circles, has a connected
subgraph of the grid graph induced by its black cells and one induced by its white cells, and has
no `2 × 2` square of four cells of one color.

Source: derived here. -/
theorem yinYangFeasible_iff (i : YinYangInstance) :
    YinYangFeasible i ↔ ∃ black : Cell i → Bool,
      (∀ u, entry i u = 1 → black u = true) ∧ (∀ u, entry i u = 2 → black u = false) ∧
      ((gridGraph i).induce {u | black u = true}).Connected ∧
      ((gridGraph i).induce {u | black u = false}).Connected ∧
      ∀ u : Cell i, ∀ (h₁ : (u.1 : ℕ) + 1 < i.2.length) (h₂ : (u.2 : ℕ) + 1 < i.1),
        ¬ (black (⟨u.1 + 1, h₁⟩, u.2) = black u ∧ black (u.1, ⟨u.2 + 1, h₂⟩) = black u ∧
          black (⟨u.1 + 1, h₁⟩, ⟨u.2 + 1, h₂⟩) = black u) := by
  unfold YinYangFeasible
  exact Iff.rfl

/-- **The decision problem, unfolded.** YIN-YANG accepts a bitstring $x$ exactly when $x$ decodes,
under the canonical bitstring encoding, to an instance that is well formed and feasible.

Source: derived here. -/
theorem yinYangDec_eq_true_iff (x : List Bool) :
    yinYangDec x = true ↔
      ∃ i, MetaMathlibExt.BitstringEncoding.bitDecode (α := YinYangInstance) x = some i ∧
        WellFormed i ∧ YinYangFeasible i := by
  unfold yinYangDec
  cases MetaMathlibExt.BitstringEncoding.bitDecode (α := YinYangInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.YinYang
