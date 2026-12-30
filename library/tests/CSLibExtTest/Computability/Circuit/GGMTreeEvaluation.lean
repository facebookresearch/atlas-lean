/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.GGMTreeEvaluation
import Mathlib.Data.Fin.VecNotation

/-! # Tests for GGM vertex evaluation, leaf order and padding -/

open Cslib.Circuits Cslib.GGMTreeEvaluationWanted

-- A zero-gate projection swaps the seed bits on the left and keeps them on the right.
private def projection : Circuit Boolean.signature 2 (2 * 2) :=
  .wiring _ ![1, 0, 0, 1]

private def bits := treeOutput projection 9 3 ![false, true]

example : bits = [true, false, false, true, false, true, true, false, false] := by decide

-- The address is big-endian. Bit 9 would be true in the untruncated leaf sequence.
example : indexedBit 9 bits ![false, false, true, true] = true := by decide
example : indexedBit 9 bits ![true, true, false, false] = false := by decide
example : indexedBit 9 bits ![true, false, false, true] = false := by decide

private def negating : Circuit Boolean.signature 1 (2 * 1) :=
  ⟨.gate .empty ⟨.not, fun _ => .input 0⟩, ![.input 0, .gate 0]⟩

private def readHalt : Option EvalState → Option Bool
  | some (.halt mem) => some (mem 0)
  | _ => none

private def run (i j t : ℕ) :=
  readHalt ((flip bind (evalStep negating (fun _ => false) i j))^[t]
    (some (.load 0 (fun _ => false))))

-- Loading the seed and halting at the root take two transitions; each level adds four.
example : run 0 0 2 = some false := by decide
example : run 2 1 9 = none := by decide
example : run 2 1 10 = some true := by decide
example : run 2 3 10 = some false := by decide

example : treeOutput (.id Boolean.signature 0) 0 0 Fin.elim0 = [] := by decide
example : indexedBit 0 [] Fin.elim0 = false := by decide

#print axioms ggm_tree_vertex_evaluation
