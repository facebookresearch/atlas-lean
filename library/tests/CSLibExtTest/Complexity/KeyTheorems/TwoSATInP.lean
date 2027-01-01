/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.TwoSATInP

/-! # Tests for the bitstring language of 2-SAT -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.TwoSATInP
open Cslib.Logic.LegacyPL

example : IsPolyTime twoSatDec := two_sat_in_p

-- Missing the terminator of the variable bound.
example : twoSatDec [true] = false := rfl

-- An empty formula and a formula containing the empty clause give opposite answers.
example : twoSatDec (bitEncode (0, ([] : CNF))) = true := by
  simp [twoSatDec]

example : twoSatDec (bitEncode (0, ([[]] : CNF))) = false := by
  simp [twoSatDec, CNF.Satisfies]

-- Repetition counts toward the width bound, even for a satisfiable clause.
example : twoSatDec (bitEncode (1, [[(0, true), (0, true), (0, true)]])) = false := by
  simp [twoSatDec]

example : twoSatDec (bitEncode (1, [[(1, true)]])) = false := by
  simp [twoSatDec]

-- The payload [false] is a noncanonical encoding of 2. The only variable used is 1.
example : twoSatDec (delimit [false] ++ bitEncode [[(1, true)]]) = true := by
  have hd : bitDecode (α := ℕ × CNF) (delimit [false] ++ bitEncode [[(1, true)]]) =
      some (2, [[(1, true)]]) := rfl
  simp only [twoSatDec, hd, decide_eq_true_eq]
  exact ⟨by decide, [false, true], rfl, by
    simp [CNF.Satisfies, CNFClause.Satisfies, CNFLiteral.Satisfies]⟩

-- A unit clause forces the second variable through a binary implication.
example : twoSatDec (bitEncode (2, [[(0, true)], [(0, false), (1, true)]])) = true := by
  simp only [twoSatDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by decide, [true, true], rfl, ?_⟩
  simp [CNF.Satisfies, CNFClause.Satisfies, CNFLiteral.Satisfies]
  exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩

-- Two mutually inconsistent unit clauses.
example : twoSatDec (bitEncode (1, [[(0, true)], [(0, false)]])) = false := by
  simp [twoSatDec, CNF.Satisfies, CNFClause.Satisfies, CNFLiteral.Satisfies]
