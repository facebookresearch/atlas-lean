/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CuttingStock

/-!
# Tests for the reduction from SAT to CUTTING STOCK
-/

namespace CSLibExtTest.Complexity.NPComplete.CuttingStock

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.CuttingStock

example : Cslib.Complexity.PolyManyOneRed satDec cuttingStockDec :=
  satDec_polyManyOneRed_cuttingStock

-- One map distinguishes an empty formula, a formula with an empty clause, and a truncated code.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    cuttingStockDec (f (encodeCNF [])) = true ∧
    cuttingStockDec (f (encodeCNF [[]])) = false ∧ cuttingStockDec (f []) = false := by
  obtain ⟨f, hp, he⟩ := satDec_polyManyOneRed_cuttingStock
  refine ⟨f, hp, ?_⟩
  rw [← he, ← he, ← he]
  have yes : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
  have no : encodeCNF [[]] ∉ SATLang := by
    rintro ⟨φ, hφ, hs⟩
    obtain rfl := encodeCNF_injective hφ
    simp [CNFSat] at hs
  have bad : [] ∉ SATLang := by
    rintro ⟨φ, hφ, -⟩
    have h := congrArg List.length hφ
    rw [encodeCNF_length, List.length_nil] at h
    omega
  simp [satDec, yes, no, bad]

end CSLibExtTest.Complexity.NPComplete.CuttingStock
