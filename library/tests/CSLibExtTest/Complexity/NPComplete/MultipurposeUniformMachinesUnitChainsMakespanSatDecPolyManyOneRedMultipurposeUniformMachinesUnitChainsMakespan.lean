/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeUniformMachinesUnitChainsMakespanSatDecPolyManyOneRedMultipurposeUniformMachinesUnitChainsMakespan

/-!
# Tests for the reduction from SAT to scheduling unit chains
-/

open MetaMathlibExt.Complexity.NPComplete.MultipurposeUniformMachinesUnitChainsMakespan
open Cslib.CookLevin

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ φ, CNFSat φ → multipurposeUniformMachinesUnitChainsMakespanDec (f (encodeCNF φ)) = true) ∧
    (∀ φ, ¬ CNFSat φ → multipurposeUniformMachinesUnitChainsMakespanDec (f (encodeCNF φ)) = false) ∧
    ∀ x, decodeCNF x = none → multipurposeUniformMachinesUnitChainsMakespanDec (f x) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_multipurposeUniformMachinesUnitChainsMakespan
  have h (φ : CNF) : IsSATEncoded (encodeCNF φ) ↔ CNFSat φ := by
    simp [IsSATEncoded, encodeCNF_injective.eq_iff]
  refine ⟨f, hf, fun φ hs => ?_, fun φ hs => ?_, fun x hx => ?_⟩
  · rw [← he]
    simp [satDec, SATLang, h, hs]
  · rw [← he]
    simp [satDec, SATLang, h, hs]
  · have hn : ¬ IsSATEncoded x := by
      rintro ⟨φ, rfl, _⟩
      simp at hx
    rw [← he]
    simp [satDec, SATLang, hn]
