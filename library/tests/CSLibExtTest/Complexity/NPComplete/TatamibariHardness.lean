/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness

open MetaMathlibExt.Complexity.NPComplete.Tatamibari
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
open Cslib.Complexity.DenseSAT

-- The statement still has the original source and target.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec tatamibariDec :=
  satDec_polyManyOneRed_tatamibari

-- A dangling bit decodes to no formula clauses and yields a yes-instance.
example : tatamibariDec (emit (padDense [true])) = true := by
  classical
  rw [← emit_correct, denseSatDec, decide_eq_true_eq]
  exact ⟨[], fun _ h => by simp [decodeCNF, decodeAux] at h⟩

-- An explicit empty clause yields a no-instance.
example : tatamibariDec (emit (padDense [false, false])) = false := by
  classical
  rw [← emit_correct, denseSatDec, decide_eq_false_iff_not]
  rintro ⟨v, h⟩
  obtain ⟨j, b, he, _⟩ := h [] (by simp [decodeCNF, decodeAux])
  simp at he

-- A positive unit clause is satisfied by a one-bit assignment.
example : tatamibariDec (emit (padDense [true, false, false, false])) = true := by
  classical
  rw [← emit_correct, denseSatDec, decide_eq_true_eq]
  refine ⟨[true], ?_⟩
  intro c hc
  simp [decodeCNF, decodeAux] at hc
  subst c
  exact ⟨0, true, rfl, rfl⟩
