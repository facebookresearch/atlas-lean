/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.NonTautologyHardness
import CSLibExt.Computability.Complexity.Karp.TokThen
import CSLibExt.Logics.Propositional.CNF.Semantics

namespace MetaMathlibExt.Complexity.NPComplete.NonTautology

open Cslib.CookLevin Cslib.Complexity.Karp Cslib.Logic.LegacyPL

example : Cslib.Complexity.PolyManyOneRed satDec nonTautologyDec :=
  satDec_polyManyOneRed_nonTautology

-- Missing clause count, and a complete formula with a trailing bit.
example : TokThen.out postfixEmitter [] = [] := rfl
example : TokThen.out postfixEmitter [false, true] = [] := rfl

-- The empty conjunction and a conjunction with an empty clause differ.
example : nonTautologyDec (TokThen.out postfixEmitter [false]) = true := by
  apply (output_correct []).mpr
  exact cnfSat_iff_exists_satisfies.mpr ⟨fun _ => false, CNF.satisfies_nil _⟩

example : nonTautologyDec (output [[]]) = false := by
  rw [Bool.eq_false_iff, ne_eq, output_correct, cnfSat_iff_exists_satisfies]
  simp

-- The same multi-bit variable with opposite polarities in separate clauses.
example : nonTautologyDec (output [[(5, true)], [(5, false)]]) = false := by
  rw [Bool.eq_false_iff, ne_eq, output_correct, cnfSat_iff_exists_satisfies]
  simp

end MetaMathlibExt.Complexity.NPComplete.NonTautology
