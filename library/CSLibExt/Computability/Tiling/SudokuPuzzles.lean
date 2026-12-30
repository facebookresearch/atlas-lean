/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Logic.Equiv.Defs

/-!
# Sudoku puzzles on an infinite strip

In the sense of Greenfeld and Tao, a Sudoku puzzle of width `N` fills the board
`{0, …, N - 1} × ℤ` with digits. Along every non-vertical line the digits must form a pattern
allowed by a Sudoku rule `S`, and each column must agree, after a permutation of residues
modulo `q`, with an initial condition `C ⊆ ℤ/qℤ × D`. The `(S, C)`-Sudoku puzzle has a solution
when some `S`-Sudoku solution obeys `C`.

Cells are pairs `(n, m) : Fin N × ℤ`, and the digit set is a type `D`. The source takes `D`
nonempty and finite and the period `q ≥ 1`; the definitions need none of these assumptions.

## Main definitions

* `Cslib.Tiling.SudokuPuzzles.Board`: the board `{0, …, N - 1} × ℤ`.
* `Cslib.Tiling.SudokuPuzzles.column`, `Cslib.Tiling.SudokuPuzzles.line`: columns and
  non-vertical lines.
* `Cslib.Tiling.SudokuPuzzles.SudokuRule`: Sudoku rules.
* `Cslib.Tiling.SudokuPuzzles.IsSudokuSolution`: `S`-Sudoku solutions.
* `Cslib.Tiling.SudokuPuzzles.InitialCondition`, `Cslib.Tiling.SudokuPuzzles.Obeys`: initial
  conditions, and solutions that obey them.
* `Cslib.Tiling.SudokuPuzzles.HasSolution`: the `(S, C)`-Sudoku puzzle has a solution.

## References

* [R. Greenfeld and T. Tao, *Undecidability of translational monotilings* (Definition 3.1,
  pp. 11–12)][greenfeld2023monotilings]; the refereed version in the Journal of the European
  Mathematical Society (2025) (not read; unverified).
-/

public section

namespace Cslib.Tiling.SudokuPuzzles

variable {N : ℕ} {D : Type*}

/-- **The Sudoku board.** The board `B = {0, …, N - 1} × ℤ` of width `N`, whose elements
`(n, m)` are its cells.

Source: [R. Greenfeld and T. Tao, *Undecidability of translational monotilings* (Definition 3.1,
p. 11)][greenfeld2023monotilings]. -/
abbrev Board (N : ℕ) : Type :=
  Fin N × ℤ

/-- **Columns.** The column `{n} × ℤ` of the board through `n ∈ {0, …, N - 1}`.

Source: [R. Greenfeld and T. Tao, *Undecidability of translational monotilings* (Definition 3.1,
p. 11)][greenfeld2023monotilings]. -/
def column (n : Fin N) : Set (Board N) :=
  {c | c.1 = n}

/-- **Non-vertical lines.** For a slope `j ∈ ℤ` and an intercept `i ∈ ℤ`, the non-vertical line
`ℓ_{j,i}` of the board: the set of the cells `(n, j n + i)`, one in each column.

Source: [R. Greenfeld and T. Tao, *Undecidability of translational monotilings* (Definition 3.1,
p. 11)][greenfeld2023monotilings]. -/
def line (N : ℕ) (j i : ℤ) : Set (Board N) :=
  {c | c.2 = j * (c.1 : ℕ) + i}

/-- **Sudoku rules.** A Sudoku rule of width `N` and digit set `D`: a set of functions
`{0, …, N - 1} → D`.

Source: [R. Greenfeld and T. Tao, *Undecidability of translational monotilings* (Definition 3.1,
p. 12)][greenfeld2023monotilings]. -/
abbrev SudokuRule (N : ℕ) (D : Type*) :=
  Set (Fin N → D)

/-- **Sudoku solutions.** For a Sudoku rule `S`, a map `F` from the board to the digits is an
`S`-Sudoku solution when, for every slope `j` and intercept `i`, the function
`n ↦ F (n, j n + i)`, which reads `F` along the line `ℓ_{j,i}`, belongs to `S`.

Source: [R. Greenfeld and T. Tao, *Undecidability of translational monotilings* (Definition 3.1,
p. 12)][greenfeld2023monotilings]. -/
def IsSudokuSolution (S : SudokuRule N D) (F : Board N → D) : Prop :=
  ∀ j i : ℤ, (fun n : Fin N => F (n, j * (n : ℕ) + i)) ∈ S

/-- **Initial conditions.** An initial condition of period `q`: a set `C ⊆ ℤ/qℤ × D`.

Source: [R. Greenfeld and T. Tao, *Undecidability of translational monotilings* (Definition 3.1,
p. 12)][greenfeld2023monotilings]. -/
abbrev InitialCondition (q : ℕ) (D : Type*) :=
  Set (ZMod q × D)

/-- **Obeying an initial condition.** A map `F` from the board to the digits obeys the initial
condition `C` of period `q` when for each column `{n} × ℤ` there is a permutation `σₙ` of
`ℤ/qℤ` with `(σₙ (m mod q), F (n, m)) ∈ C` for every `m ∈ ℤ`. The source applies this to
`S`-Sudoku solutions.

Source: [R. Greenfeld and T. Tao, *Undecidability of translational monotilings* (Definition 3.1,
p. 12)][greenfeld2023monotilings]. -/
def Obeys {q : ℕ} (C : InitialCondition q D) (F : Board N → D) : Prop :=
  ∀ n : Fin N, ∃ σ : Equiv.Perm (ZMod q), ∀ m : ℤ, (σ (m : ZMod q), F (n, m)) ∈ C

/-- **Solvable Sudoku puzzles.** The `(S, C)`-Sudoku puzzle has a solution when some
`S`-Sudoku solution obeys the initial condition `C`.

Source: [R. Greenfeld and T. Tao, *Undecidability of translational monotilings* (Definition 3.1,
p. 12)][greenfeld2023monotilings]. -/
def HasSolution {q : ℕ} (S : SudokuRule N D) (C : InitialCondition q D) : Prop :=
  ∃ F : Board N → D, IsSudokuSolution S F ∧ Obeys C F

/-- **Membership in a column.** -/
@[simp]
theorem mem_column_iff {n : Fin N} {c : Board N} : c ∈ column n ↔ c.1 = n :=
  Iff.rfl

/-- **Membership in a non-vertical line.** The cell `(n, m)` lies on `ℓ_{j,i}` exactly when
`m = j n + i`. -/
@[simp]
theorem mem_line_iff {j i : ℤ} {c : Board N} : c ∈ line N j i ↔ c.2 = j * (c.1 : ℕ) + i :=
  Iff.rfl

/-- **Unfolding Sudoku solutions.** -/
theorem isSudokuSolution_iff (S : SudokuRule N D) (F : Board N → D) :
    IsSudokuSolution S F ↔ ∀ j i : ℤ, (fun n : Fin N => F (n, j * (n : ℕ) + i)) ∈ S :=
  Iff.rfl

/-- **Unfolding obedience to an initial condition.** -/
theorem obeys_iff {q : ℕ} (C : InitialCondition q D) (F : Board N → D) :
    Obeys C F ↔ ∀ n : Fin N, ∃ σ : Equiv.Perm (ZMod q), ∀ m : ℤ, (σ (m : ZMod q), F (n, m)) ∈ C :=
  Iff.rfl

/-- **Unfolding solvability.** -/
theorem hasSolution_iff {q : ℕ} (S : SudokuRule N D) (C : InitialCondition q D) :
    HasSolution S C ↔ ∃ F : Board N → D, IsSudokuSolution S F ∧ Obeys C F :=
  Iff.rfl

/-- **Cells of a line.** For every `n ∈ {0, …, N - 1}`, the cell `(n, j n + i)` lies on the line
`ℓ_{j,i}`. -/
theorem mem_line_of_eq {j i : ℤ} (n : Fin N) : ((n, j * (n : ℕ) + i) : Board N) ∈ line N j i :=
  mem_line_iff.2 rfl

end Cslib.Tiling.SudokuPuzzles
