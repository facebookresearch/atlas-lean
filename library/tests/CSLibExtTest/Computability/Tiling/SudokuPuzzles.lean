/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Tiling.SudokuPuzzles

/-! # Tests for Sudoku puzzles on an infinite strip -/

namespace Cslib.Tiling.SudokuPuzzles

variable {N : ℕ} {D : Type*}

/-- Under the rule allowing every pattern, every filling of the board is a solution. -/
example (F : Board N → D) : IsSudokuSolution (Set.univ : SudokuRule N D) F :=
  (isSudokuSolution_iff _ F).2 fun _ _ => Set.mem_univ _

/-- Every filling obeys the initial condition allowing every pair. -/
example {q : ℕ} (F : Board N → D) : Obeys (Set.univ : InitialCondition q D) F :=
  (obeys_iff _ F).2 fun _ => ⟨Equiv.refl _, fun _ => Set.mem_univ _⟩

/-- With any digit available, the puzzle allowing everything has a solution. -/
example {q : ℕ} (d : D) :
    HasSolution (Set.univ : SudokuRule N D) (Set.univ : InitialCondition q D) :=
  (hasSolution_iff _ _).2 ⟨fun _ => d, (isSudokuSolution_iff _ _).2 fun _ _ => Set.mem_univ _,
    (obeys_iff _ _).2 fun _ => ⟨Equiv.refl _, fun _ => Set.mem_univ _⟩⟩

/-- The empty rule has no solution, so no puzzle with it has one. -/
example {q : ℕ} (C : InitialCondition q D) : ¬ HasSolution (∅ : SudokuRule N D) C := by
  rintro h
  obtain ⟨F, hF, -⟩ := (hasSolution_iff _ _).1 h
  exact (isSudokuSolution_iff _ F).1 hF 0 0

/-- A constant filling is a solution of the rule made of the constant pattern alone. -/
example (d : D) : IsSudokuSolution ({fun _ => d} : SudokuRule N D) (fun _ => d) :=
  (isSudokuSolution_iff _ _).2 fun _ _ => rfl

/-- The cell `(n, j n + i)` lies on the line of slope `j` and intercept `i`, and on the column
through `n`. -/
example (j i : ℤ) (n : Fin N) :
    ((n, j * (n : ℕ) + i) : Board N) ∈ line N j i ∧ ((n, j * (n : ℕ) + i) : Board N) ∈ column n :=
  ⟨mem_line_of_eq n, mem_column_iff.2 rfl⟩

end Cslib.Tiling.SudokuPuzzles
