/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.StraightLineStrassen
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for Strassen's straight-line program

Concrete integer and binary-field products, a counterexample over the natural numbers (whose
subtraction truncates, so the ring hypothesis cannot be dropped), the field instance of the
matrix-multiplication predicate, and the block form at block sizes zero and one.
-/

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic

@[expose] public section

namespace StraightLineProgram

example : (strassenProgram ℤ).length = 25 ∧ (strassenProgram ℤ).mulCount = 7 ∧
    (strassenProgram ℤ).addSubCount = 18 := ⟨rfl, rfl, rfl⟩

/-- A concrete integer product: the run returns the product entries. -/
example : ((strassenProgram ℤ).run (matrixInput !![1, 2; 3, 4] !![5, 6; 7, 8]) Fin.elim0).ret
    = fun ij => (!![19, 22; 43, 50] : Matrix (Fin 2) (Fin 2) ℤ) ij.1 ij.2 := by
  funext ij
  rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> rfl

/-- The same product read from the compiled circuit at the last entry. -/
example :
    (strassenProgram ℤ).toCircuit.evaluate (matrixInput !![1, 2; 3, 4] !![5, 6; 7, 8]) (1, 1) =
      50 := by
  rw [evaluate_toCircuit_strassenProgram]
  decide

/-- Characteristic two: subtraction equals addition and the product is still correct. -/
example :
    (strassenProgram (ZMod 2)).toCircuit.evaluate
      (matrixInput !![1, 1; 0, 1] !![1, 0; 1, 1]) (0, 0) = 0 := by
  rw [evaluate_toCircuit_strassenProgram]
  decide

/-- Over the natural numbers, truncated subtraction breaks the identity: with
`x = !![0, 0; 0, 1]` and `y = !![1, 0; 0, 0]` the product is zero but the run returns 1 at
`(0, 0)`. -/
example :
    ((strassenProgram ℕ).run (matrixInput !![0, 0; 0, 1] !![1, 0; 0, 0]) Fin.elim0).ret (0, 0) ≠
      (!![0, 0; 0, 1] * !![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℕ) 0 0 := by
  decide

/-- Twenty-five ticks on every input. -/
example (x : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → ℤ) :
    ((strassenProgram ℤ).run x Fin.elim0).time = 25 :=
  time_run_strassenProgram x

example : IsMatrixMultiplication (m := 2) (r := 2) (n := 2) (strassenProgram ℚ).toCircuit :=
  isMatrixMultiplication_toCircuit_strassenProgram ℚ

example : (strassenProgram ℚ).toCircuit.size = 25 := size_toCircuit_strassenProgram ℚ

/-- Block size zero: both sides are the empty matrix. -/
example (a b : Matrix (Fin 2) (Fin 2) (Matrix (Fin 0) (Fin 0) ℤ)) :
    Matrix.fromBlocks
        (((strassenProgram _).run (matrixInput a b) Fin.elim0).ret (0, 0))
        (((strassenProgram _).run (matrixInput a b) Fin.elim0).ret (0, 1))
        (((strassenProgram _).run (matrixInput a b) Fin.elim0).ret (1, 0))
        (((strassenProgram _).run (matrixInput a b) Fin.elim0).ret (1, 1)) =
      Matrix.fromBlocks (a 0 0) (a 0 1) (a 1 0) (a 1 1) *
        Matrix.fromBlocks (b 0 0) (b 0 1) (b 1 0) (b 1 1) :=
  fromBlocks_run_strassenProgram a b

/-- Block size one over a noncommutative ring of matrices. -/
example (a b : Matrix (Fin 2) (Fin 2) (Matrix (Fin 1) (Fin 1) (Matrix (Fin 2) (Fin 2) ℤ))) :
    Matrix.fromBlocks
        (((strassenProgram _).run (matrixInput a b) Fin.elim0).ret (0, 0))
        (((strassenProgram _).run (matrixInput a b) Fin.elim0).ret (0, 1))
        (((strassenProgram _).run (matrixInput a b) Fin.elim0).ret (1, 0))
        (((strassenProgram _).run (matrixInput a b) Fin.elim0).ret (1, 1)) =
      Matrix.fromBlocks (a 0 0) (a 0 1) (a 1 0) (a 1 1) *
        Matrix.fromBlocks (b 0 0) (b 0 1) (b 1 0) (b 1 1) :=
  fromBlocks_run_strassenProgram a b

end StraightLineProgram

end

end Cslib.Complexity.Algebraic
