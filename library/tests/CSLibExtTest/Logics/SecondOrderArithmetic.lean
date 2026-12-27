/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.SecondOrderArithmetic

/-! # Tests for second-order arithmetic in the full standard model -/

namespace Cslib.Logic.SecondOrderArithmetic.Tests

open FOL

-- Number terms use the standard arithmetic structure.
private def squareIsSuccessor : Formula 2 0 false :=
  .equal (.func .mul ![.var 0, .var 0])
    (.func .add ![.var 1, .func .succ ![Arithmetic.zeroTerm]])

example (n k : ℕ) : squareIsSuccessor.Realize ![n, k] Fin.elim0 ↔ n * n = k + 1 := Iff.rfl

-- A number binder shifts the old number variable but not the free set variable.
private def initialSegment : Formula 1 1 false :=
  .allNat (.imp (.lt (.var 0) (.var 1)) (.mem (.var 0) 0))

example (n : ℕ) (S : Set ℕ) : initialSegment.Realize ![n] ![S] ↔ ∀ k < n, k ∈ S := Iff.rfl

-- A set binder shifts the old set variable but not the free number variable.
example (n : ℕ) (S : Set ℕ) :
    (Formula.allSet (.mem (.var 0) 1) : Formula 1 1 true).Realize ![n] ![S] ↔
      ∀ _ : Set ℕ, n ∈ S := Iff.rfl

-- An arithmetical formula with one free set variable and no free number variables.
private def covers : Formula 0 1 false := .allNat (.mem (.var 0) 0)

-- The set domain includes both the whole infinite set of numbers and the empty set.
example : (Formula.exSet covers).Realize Fin.elim0 Fin.elim0 := by
  exact ⟨Set.univ, fun n => Set.mem_univ n⟩

example : ¬ (Formula.allSet (.exNat (.mem (.var 0) 0)) : Formula 0 0 true).Realize
    Fin.elim0 Fin.elim0 := by
  intro h
  obtain ⟨n, hn⟩ := h ∅
  exact Set.notMem_empty n hn

-- Implication propagates a set quantifier from either side, even under a number binder.
example : Formula 0 0 true := .imp (.exSet covers) .bot
example : Formula 0 0 true := .allNat (.imp .bot (.allSet initialSegment))

end Cslib.Logic.SecondOrderArithmetic.Tests
