/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ErasedColumnSolver
import Mathlib.Algebra.Field.ZMod
meta import CSLibExt.Coding.ErasedColumnSolver
meta import Mathlib.Algebra.Field.ZMod
meta import Mathlib.Data.Fin.VecNotation

/-! # Erasure solving with a skipped row, redundant checks, and inconsistent data -/

namespace Cslib.CodingTheory.ErasedColumnSolverTests

open ErasedColumnSolver LinearCode Matrix Finset

private abbrev F := ZMod 3
private abbrev Word := Fin 4 → F

-- Four ternary repetition checks, of rank three. The first row cannot pivot in column zero.
private def H : Matrix (Fin 4) (Fin 4) F := !![0, 1, 2, 0; 1, 2, 0, 0; 0, 0, 1, 2; 1, 0, 2, 0]
private def S : Finset (Fin 4) := {0, 1}

#guard decode H S ![0, 0, 2, 2] == some ![2, 2, 2, 2]
#guard decode H S ![0, 0, 2, 1] == none

private lemma short : (S.card : ℕ∞) < (ofParityCheck H).minDist := by
  have hd : 4 ≤ (ofParityCheck H).minDist := by
    rw [minDist_eq_minWeight, le_minWeight_iff]
    intro w hw hn
    have h : ∀ x : Word, H *ᵥ x = 0 → x ≠ 0 → 4 ≤ hammingNorm x := by decide +kernel
    exact_mod_cast h w hw hn
  exact lt_of_lt_of_le (by decide : (S.card : ℕ∞) < 4) hd

example : LinearIndependent F (H.submatrix id (Subtype.val : S → Fin 4)).col :=
  independent_of_short H S short

-- The short-mask specification identifies every possible return, independent of erased fillers.
example : decode H S ![1, 2, 2, 2] = some ![2, 2, 2, 2] := by
  apply ((decode_spec H S _).2.2 short _).mpr
  exact ⟨by change H *ᵥ _ = 0; decide, by decide⟩

-- If both ends of the only effective check are erased, the columns are dependent. The solver
-- still returns a completion; for 001 the words 001 and 111 are both valid completions.
private def H' : Matrix (Fin 2) (Fin 3) F := !![1, 2, 0; 2, 1, 0]
private def both : Finset (Fin 3) := {0, 1}

#guard decode H' both ![0, 0, 1] == some ![0, 0, 1]

example : (![0, 0, 1] : Fin 3 → F) ∈ ofParityCheck H' ∧
    (![1, 1, 1] : Fin 3 → F) ∈ ofParityCheck H' := by
  change H' *ᵥ _ = 0 ∧ H' *ᵥ _ = 0
  decide

end Cslib.CodingTheory.ErasedColumnSolverTests
