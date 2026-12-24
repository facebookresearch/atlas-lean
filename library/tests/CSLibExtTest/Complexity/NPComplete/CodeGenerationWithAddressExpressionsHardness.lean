/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressionsHardness

open MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithAddressExpressions
open Cslib.Complexity

example : Cslib.Complexity.PolyManyOneRed
    Karp.sat3Dec codeGenerationWithAddressExpressionsDec :=
  sat3Dec_polyManyOneRed_codeGenerationWithAddressExpressions

-- The scanner preserves empty slots and both signs, and ignores an unfinished row.
private def rowProbe := [false, true, true, false, true, true, false, false, true, false]

example : literals rowProbe 0 0 = none := by decide
example : literals rowProbe 0 1 = some true := by decide
example : literals rowProbe 0 2 = some false := by decide
example : (grid rowProbe).clauses = 1 := by decide

-- A single positive literal is satisfiable.
example : codeGenerationWithAddressExpressionsDec
    (reduceDense [true, false, false, false]) = true := by
  rw [← reduceDense_correct]
  simp only [DenseSAT.denseSatDec, decide_eq_true_eq]
  refine ⟨[true], ?_⟩
  intro c hc
  change c ∈ [[some true]] at hc
  obtain rfl : c = [some true] := List.mem_singleton.mp hc
  exact ⟨0, true, rfl, rfl⟩

-- An explicit empty clause is unsatisfiable.
example : codeGenerationWithAddressExpressionsDec (reduceDense [false, false]) = false := by
  classical
  rw [← reduceDense_correct, Bool.eq_false_iff]
  change ¬ (decide (DenseSAT.SAT [false, false]) = true)
  rw [decide_eq_true_eq]
  rintro ⟨a, ha⟩
  exact DenseSAT.clauseSat_nil a (ha [] (by change [] ∈ [[]]; simp))
