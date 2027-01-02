/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.CNF.QResolution

open Cslib.Logic.LegacyPL.QResolution

private def EA : Formula where
  quantifiers := [(true, 0), (false, 1)]
  matrix := [[(0, true), (1, true)], [(0, false), (1, false)]]
  distinct := by decide
  closed := by
    intro C hC l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
      rcases hl with rfl | rfl <;>
      first | exact ⟨true, by decide⟩ | exact ⟨false, by decide⟩

private def AEA : Formula := ⟨[(false, 1), (true, 0), (false, 2)], [], by decide, by simp⟩
private def AA : Formula := ⟨[(false, 0), (false, 1)], [], by decide, by simp⟩

local notation "x₊" => Literal.signed 0 true
local notation "x₋" => Literal.signed 0 false
local notation "u₊" => Literal.signed 1 true
local notation "u₋" => Literal.signed 1 false
local notation "u⋆" => Literal.merged 1

-- The whole LD-Q-Res derivation: matrix axioms, merge, and reduction of the merged literal.
example : Refutable .ldQRes EA := by
  apply Derives.reduce (C := {u⋆}) (l := u⋆)
  · apply Derives.resolve (x := 0) (C := {x₊, u₊}) (D := {x₋, u₋})
    · exact Derives.ax (C := [(0, true), (1, true)]) (by decide) (by decide)
    · exact Derives.ax (C := [(0, false), (1, false)]) (by decide) (by decide)
    · decide
  · decide

-- A tautological matrix clause cannot be introduced as an axiom.
example : ¬ (Clause.ofCNF [(0, true), (0, false)]).Consistent := by decide

-- Short resolution cannot introduce a merge, and an earlier universal cannot merge in LD.
example : ¬ ResolutionStep .qRes EA 0 {x₊, u₊} {x₋, u₋} {u⋆} := by decide
example : ¬ ResolutionStep .ldQRes AEA 0 {x₊, u₊} {x₋, u₋} {u⋆} := by decide

-- Universal pivots are not allowed in Q-Res, but they are allowed in QU-Res.
example : ¬ ResolutionStep .qRes AA 0 {x₊} {x₋} ∅ := by decide
example : ResolutionStep .quRes AA 0 {x₊} {x₋} ∅ := by decide

-- LQU⁺ permits a universal pivot with a later merge in the very same block.
example : ResolutionStep .lquPlusRes AA 0 {x₊, u₊} {x₋, u₋} {u⋆} := by decide
example : ¬ ResolutionStep .quRes AA 0 {x₊, u₊} {x₋, u₋} {u⋆} := by decide
example : ¬ ResolutionStep .lquPlusRes AA 0 {Literal.merged 0} {x₋} ∅ := by decide

-- A shared old merge is checked again, but a one-sided old merge is carried through.
example : ¬ ResolutionStep .ldQRes AEA 0 {x₊, u⋆} {x₋, u⋆} {u⋆} := by decide
example : ResolutionStep .ldQRes AEA 0 {x₊, u⋆} {x₋} {u⋆} := by decide

-- Only a later existential blocks reduction; another later universal does not.
example : ¬ ReductionStep AEA {u₊, x₊} u₊ {x₊} := by decide
example : ReductionStep AA {x₊, u₊} x₊ {u₊} := by decide
