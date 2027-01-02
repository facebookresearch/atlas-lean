/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.MatrixBooleanCircuit
meta import CSLibExt.Computability.Circuit.MatrixBooleanCircuit
import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Data.Fin.VecNotation

/-! # Tests for Boolean circuits in adjacency-matrix form -/

open Cslib.Circuits

-- Every edge points to a smaller number. Vertex 0 computes (x₀ ∧ x₁) ∨ ¬x₀.
private def implication : MatrixBooleanCircuit 2 where
  size := 5
  kind := ![.inr .or, .inr .and, .inr .not, .inl 1, .inl 0]
  output := 0
  edge u v := match v.val with
    | 0 => u == 1 || u == 2
    | 1 => u == 3 || u == 4
    | 2 => u == 4
    | _ => false
  inputs := by unfold ExistsUnique; decide
  fanIn := by decide
  acyclic := by
    apply Subrelation.wf _ (measure fun i : Fin 5 => i.rev.val).wf
    intro u v
    change _ → u.rev.val < v.rev.val
    decide +revert

#guard implication.eval ![false, false]
#guard implication.eval ![false, true]
#guard !(implication.eval ![true, false])
#guard implication.eval ![true, true]

-- Marking an input instead changes the result without adding a vertex.
#guard ({ implication with output := (4 : Fin 5) } : MatrixBooleanCircuit 2).eval ![true, false]

#guard implication.description ==
  ([true, false, true],
   [(.inr .or, true), (.inr .and, false), (.inr .not, false), (.inl 1, false), (.inl 0, false)],
   [false, false, false, false, false,
    true, false, false, false, false,
    true, false, false, false, false,
    false, true, false, false, false,
    false, true, true, false, false])

private def fixedBit (b : Bool) : MatrixBooleanCircuit 0 where
  size := 1
  kind _ := .inr (.const b)
  output := 0
  edge _ _ := false
  inputs := fun i => Fin.elim0 i
  fanIn := by intro; rfl
  acyclic := ⟨fun i => .intro i (by simp)⟩

#guard (fixedBit true).eval Fin.elim0
#guard !((fixedBit false).eval Fin.elim0)
