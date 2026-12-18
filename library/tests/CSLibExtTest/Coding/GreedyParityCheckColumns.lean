/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.GreedyParityCheckColumns
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-!
# Greedy binary parity checks

For three check rows at target distance three, only the zero column and the previously used
columns are forbidden. A complete list in binary numeric order therefore produces each of the
seven nonzero columns once, in that order.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace GreedyParityCheckColumnsTest

open Finset Matrix Cslib.CodingTheory Cslib.CodingTheory.GreedyParityCheckColumns LinearCode Module

/-- **Binary order for the three-row regression.**
List all eight binary triples in increasing binary numeric order, with the first coordinate as
the most significant bit. The greedy search skips the initial all-zero candidate.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.7, p. 89 (diagnostic order chosen here). -/
def order3 : List (Fin 3 → ZMod 2) :=
  [![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]]

private lemma complete3 (b : Fin 3 → ZMod 2) : b ∈ order3 := by decide +revert

example : (3 : ℕ∞) ≤ (ofParityCheck (build 1 order3 7)).minDist ∧
    4 ≤ finrank (ZMod 2) (ofParityCheck (build 1 order3 7)) := by
  have hb := parameters order3 complete3 (by decide : 0 < 7) (by decide : 2 ≤ 3) (by decide)
  exact hb.2

-- All seven computed columns, not just the numerical volume condition.
example : List.ofFn (build 1 order3 7).col = order3.tail := by decide +kernel

-- For target distance four, the sum of two previous columns is also forbidden. On step three
-- the search skips 011 although it has not been used, choosing 100 instead.
example : (build 2 order3 3).col 2 = ![1, 0, 0] := by decide +kernel

-- At n=4 the strict volume hypothesis still holds for distance four (7 < 8).
example : List.ofFn (build 2 order3 4).col = [![0, 0, 1], ![0, 1, 0], ![1, 0, 0], ![1, 1, 1]] ∧
    (4 : ℕ∞) ≤ (ofParityCheck (build 2 order3 4)).minDist := by
  exact ⟨by decide +kernel,
    (parameters order3 complete3 (by decide : 0 < 4) (by decide : 2 ≤ 4) (by decide)).2.1⟩

-- Over a nonbinary field all nonzero coefficients matter. The candidate (2,0) is unused but
-- forbidden because it is twice the already chosen (1,0).
example : let candidates : List (Fin 2 → ZMod 3) := [![0, 0], ![1, 0], ![2, 0], ![0, 1]]
    List.ofFn (build 1 candidates 2).col = [![1, 0], ![0, 1]] := by decide +kernel

end GreedyParityCheckColumnsTest
