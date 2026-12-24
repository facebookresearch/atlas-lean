/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CoveringIntegerProgrammingHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # SAT reduces to COVERING INTEGER PROGRAMMING: preserved answers and NP-hardness -/

namespace CSLibExtTest.Complexity.NPComplete.CoveringIntegerProgrammingHardness

open Cslib.Complexity Cslib.CookLevin MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CoveringIntegerProgramming

-- The reduction sends the empty formula, satisfied by every assignment, to a yes-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    coveringIntegerProgrammingDec (f (encodeCNF [])) = true := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_coveringIntegerProgramming
  refine ⟨f, hf, (h _).symm.trans ?_⟩
  simp only [satDec, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
  exact ⟨[], rfl, fun _ => false, by simp⟩

-- It sends the formula with one empty clause, which no assignment satisfies, to a no-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    coveringIntegerProgrammingDec (f (encodeCNF [[]])) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_coveringIntegerProgramming
  refine ⟨f, hf, (h _).symm.trans ?_⟩
  simp only [satDec, ite_eq_right_iff, Bool.true_eq_false, imp_false]
  rintro ⟨φ, he, v, hv⟩
  obtain rfl := encodeCNF_injective he
  simpa using hv [] (by simp)

-- Malformed input: the empty bit string encodes no formula and goes to a no-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    coveringIntegerProgrammingDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_coveringIntegerProgramming
  refine ⟨f, hf, (h _).symm.trans ?_⟩
  simp only [satDec, ite_eq_right_iff, Bool.true_eq_false, imp_false]
  rintro ⟨φ, he, -⟩
  simp [encodeCNF] at he

-- The program of one edge `(0, 1)`: two variables, the constraint `x₀ + x₁ ≥ 1`, unit costs
-- and bound 1, solved by `x = (1, 0)`.
example : coveringIntegerProgrammingDec
    (bitEncode ((2, [([(1, 1), (1, 1)], (1, 1))], [(1, 1), (1, 1)], 1) :
      CoveringIntegerProgrammingInstance)) = true := by
  simp only [coveringIntegerProgrammingDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, InUnit], [1, 0], rfl, ?_, ?_⟩
  · simp [dot, toRat]
  · simp [dot, toRat]

-- COVERING INTEGER PROGRAMMING is NP-hard.
example : NPHard coveringIntegerProgrammingDec :=
  NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_coveringIntegerProgramming

end CSLibExtTest.Complexity.NPComplete.CoveringIntegerProgrammingHardness
