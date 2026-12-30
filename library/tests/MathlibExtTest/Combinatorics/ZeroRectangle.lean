/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ZeroRectangle
import Mathlib.Tactic

/-! # Sharp side sums, non-isolated obstructions, and empty columns -/

open Finset
open MathlibExt.Combinatorics.ZeroRectangle

namespace MathlibExtTest.ZeroRectangle

-- Every row and column is incident to an edge. But the first three rows all need
-- column zero, so a maximum matching leaves two, not just one, unmatched rows.
private def crowded : Matrix (Fin 4) (Fin 4) Bool :=
  Matrix.of fun i j => decide (i = 3 ∨ j = 0)

private def rowSet : Finset (Fin 4) := {0, 1, 2}
private def colSet : Finset (Fin 4) := {1, 2, 3}

private theorem obstruction : IsZero crowded rowSet colSet := by
  intro i hi j hj
  fin_cases i <;> fin_cases j <;> norm_num [rowSet, colSet, crowded] at *

example (d : ℕ) : (∃ S : Finset (Fin 4), Matchable crowded S ∧ 4 ≤ S.card + d) ↔ 2 ≤ d := by
  constructor
  · intro h
    have cert := (matchable_with_deficit_iff crowded d).1 h rowSet colSet obstruction
    have hi : rowSet.card = 3 := by decide
    have hj : colSet.card = 3 := by decide
    rw [Fintype.card_fin, hi, hj] at cert
    omega
  · intro h
    let S : Finset (Fin 4) := {0, 3}
    have size : S.card = 2 := by decide
    refine ⟨S, ⟨⟨Subtype.val, Subtype.val_injective⟩, ?_⟩, by omega⟩
    intro i
    have hi := i.property
    simp only [S, mem_insert, mem_singleton] at hi
    change decide ((i : Fin 4) = 3 ∨ (i : Fin 4) = 0) = true
    exact decide_eq_true (Or.symm hi)

-- A rectangle exactly at the boundary (side sum n) does not rule out a perfect matching.
example : let M : Matrix (Fin 4) (Fin 4) Bool := Matrix.of fun i j => decide (i = j)
    IsZero M {0, 1} {2, 3} ∧ ¬ ∃ I J, IsZero M I J ∧ 4 < I.card + J.card := by
  intro M
  have z : IsZero M {0, 1} {2, 3} := by
    intro i hi j hj
    fin_cases i <;> fin_cases j <;> norm_num [M] at *
  refine ⟨z, ?_⟩
  intro bad
  exact (no_perfect_iff_zero_rectangle M).2 bad ⟨1, by intro i; simp [M]⟩

-- With no columns there are no edges: all r rows are missed, and the largest zero
-- rectangle uses all r rows and the empty column set.
example (r : ℕ) (M : Matrix (Fin r) (Fin 0) Bool) :
    ∃ S I J, Matchable M S ∧ IsZero M I J ∧ S.card = 0 ∧ I.card = r ∧ J.card = 0 := by
  obtain ⟨S, I, J, mat, z, _, largest, _, equal⟩ := maximum_matching_witness M
  have empty : J = ∅ := Subsingleton.elim _ _
  have lb := largest univ ∅ (by simp [IsZero])
  simp [empty] at lb equal
  exact ⟨S, I, J, mat, z, by omega, by omega, by simp [empty]⟩

end MathlibExtTest.ZeroRectangle
