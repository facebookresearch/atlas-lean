/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ConsistentTwoTermDNFHardness

/-! # Tests for the reduction to CONSISTENT 2-TERM DNF -/

open MetaMathlibExt.Complexity.NPComplete.ConsistentTwoTermDNF
open Cslib.CookLevin

-- The empty dense formula has just the reference coordinate and no negative example.
example : instanceOf [] = (1, [[true]], []) := by decide

-- An empty clause gives a negative example identical to a singleton positive.
example : ¬ ConsistentTwoTermDNFFeasible (instanceOf [false, false]) := by
  rintro ⟨φ, -, -, hp, hn⟩
  let x := [false, false, false, false, true]
  exact hn x (by unfold x; decide) (hp x (by unfold x; decide))

-- The two polarities of the first variable have different coordinates.
example : clauseEdge [true, false, false, false] 0 = {0, 8} := by decide
example : clauseEdge [true, true, false, false] 0 = {4, 8} := by decide

-- One polynomial-time function accepts the empty conjunction but rejects missing input.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    consistentTwoTermDNFDec (f (encodeCNF [])) = true ∧ consistentTwoTermDNFDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_consistentTwoTermDNF
  refine ⟨f, hf, ?_, ?_⟩
  · have hm : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
    rw [← he]
    simp [satDec, hm]
  · rw [← he, satDec, ite_eq_right]
    rintro ⟨φ, h, -⟩
    simp [encodeCNF] at h
