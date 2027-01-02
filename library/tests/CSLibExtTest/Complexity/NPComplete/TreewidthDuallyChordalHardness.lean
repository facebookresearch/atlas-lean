/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TreewidthDuallyChordalHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Logics.Propositional.CNF.Semantics

/-! # The empty CNF, an empty clause, and a truncated input under the same reduction -/

namespace CSLibExtTest.Complexity.NPComplete.TreewidthDuallyChordalHardness

open Cslib.CookLevin Cslib.Logic.LegacyPL
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.TreewidthDuallyChordal

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    treewidthDuallyChordalDec (f (encodeCNF [])) = true ∧
    treewidthDuallyChordalDec (f (encodeCNF [[]])) = false ∧
    treewidthDuallyChordalDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_treewidthDuallyChordal
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF, cnfSat_iff_exists_satisfies]
    exact ⟨fun _ => false, by simp [CNF.Satisfies]⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF, cnfSat_iff_exists_satisfies]
    simp [CNF.Satisfies, CNFClause.Satisfies]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.TreewidthDuallyChordalHardness
