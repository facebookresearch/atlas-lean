/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.IterAndEitherSolution

/-! # Tests for ITER and EITHER-SOLUTION -/

namespace CSLibExtTest.Computability.Complexity.IterAndEitherSolution

open Cslib.Complexity Cslib.SearchProblemsWanted MetaMathlibExt.BitstringEncoding

-- The circuit sends 00 to 01, 01 to 10, and fixes 10 and 11.
private def chain : Iter.Instance :=
  (2, [(1, 0, 1), (0, 0, 1), (2, 2, 0), (1, 3, 4)], [2, 5])

private theorem chain_valid : chain.Valid := by
  unfold Iter.Instance.Valid BoolCircuitCode.WellFormed
    MetaMathlibExt.Complexity.NPComplete.CircuitSat.WellFormed
  decide

-- A move must end at a fixed point, and the fixed point itself is not an answer.
example : ¬ chain.IsSolution [false, false] ∧ chain.IsSolution [false, true] ∧
    ¬ chain.IsSolution [true, false] ∧ ¬ chain.IsSolution [true, true] ∧
    ¬ chain.IsSolution [false] := by
  unfold Iter.Instance.IsSolution
  decide

example : iter (bitEncode chain) (bitEncode [false, true]) = true := by
  have h : ∀ v : List Bool, v.length = chain.1 → v ≤ chain.2.eval v := by
    intro v hv
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hv
    cases a <;> cases b <;> decide
  rw [iter_eq_true_iff_of_inflationary chain_valid h]
  exact ⟨[false, true], rfl, by decide⟩

-- The maximum turns the backward step of a NOT gate into a fixed point, not a solution.
example : Iter.Instance.IsSolution (1, [(2, 0, 0)], [1]) [false] ∧
    ¬ Iter.Instance.IsSolution (1, [(2, 0, 0)], [1]) [true] := by
  unfold Iter.Instance.IsSolution
  decide

-- Fixing the initial vertex is forbidden, even for well-formed circuits.
example (y : List Bool) : iter (bitEncode ((1, [], [0]) : Iter.Instance)) y = true ↔ y = [] := by
  have h : ¬ Iter.Instance.Valid (1, [], [0]) := fun hv => (lt_irrefl [false]) hv.2
  simp [iter, decodedSearch, h]

example : ¬ Iter.Instance.Valid (0, [], []) := fun h => (lt_irrefl ([] : List Bool)) h.2

example (y : List Bool) : iter [true] y = true ↔ y = [] := by
  have h : bitDecode (α := Iter.Instance) [true] = none := rfl
  simp [iter, decodedSearch, h]

example (s : List Bool) : ∃ y, iter s y = true := iter_total s

-- Either component may supply an answer; neither a tag nor an extra encoding is required.
example (A B : SearchRel) (a b y : List Bool) :
    eitherSolution A B (bitEncode (a, b)) y = true ↔ A a y = true ∨ B b y = true := by
  simp [eitherSolution]

example (A B : SearchRel) (y : List Bool) : eitherSolution A B [] y = true ↔ y = [] := by
  have h : bitDecode (α := List Bool × List Bool) [] = none := rfl
  simp [eitherSolution, h]

end CSLibExtTest.Computability.Complexity.IterAndEitherSolution
