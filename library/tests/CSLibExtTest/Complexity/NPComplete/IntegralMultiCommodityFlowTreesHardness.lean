/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTreesHardness
import CSLibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTreesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # Tests for the SAT reduction to integral multicommodity flow on trees -/

open MetaMathlibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTrees
open Cslib.CookLevin

/-- The reduction and membership results apply to the same decision problem. -/
example : Cslib.Complexity.NPComplete integralMultiCommodityFlowTreesDec :=
  Cslib.Complexity.NPComplete.mk integralMultiCommodityFlowTrees_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_integralMultiCommodityFlowTrees)

/-- The empty formula is accepted, whereas the empty bit string is not a formula. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    integralMultiCommodityFlowTreesDec (f (encodeCNF [])) = true ∧
    integralMultiCommodityFlowTreesDec (f []) = false := by
  classical
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_integralMultiCommodityFlowTrees
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h]
  have yes : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, fun _ hc => nomatch hc⟩
  have no : [] ∉ SATLang := by
    rintro ⟨φ, he, _⟩
    have hd := decodeCNF_encodeCNF φ
    rw [he] at hd
    simp [decodeCNF, decodeCNFAux, readUnaryLength] at hd
  simp [satDec, yes, no]
