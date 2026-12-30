/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaxBisectionUnitDiskHardness

namespace CSLibExtTest.Complexity.NPComplete.MaxBisectionUnitDiskHardness

open MetaMathlibExt.Complexity.NPComplete.MaxBisectionUnitDisk
open Cslib.CookLevin

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec maxBisectionUnitDiskDec :=
  satDec_polyManyOneRed_maxBisectionUnitDisk

-- The same reduction accepts the empty conjunction, rejects a single empty clause,
-- and rejects an unterminated clause-count prefix.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    maxBisectionUnitDiskDec (f (encodeCNF [])) = true ∧
    maxBisectionUnitDiskDec (f (encodeCNF [[]])) = false ∧
    maxBisectionUnitDiskDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_maxBisectionUnitDisk
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← h]
  · have yes : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
    simp [satDec, yes]
  · have no : encodeCNF [[]] ∉ SATLang := by
      rintro ⟨φ, he, v, hv⟩
      rw [encodeCNF_injective he] at hv
      simp at hv
    simp [satDec, no]
  · have bad : [true] ∉ SATLang := by
      rintro ⟨φ, he, -⟩
      have hd := decodeCNF_encodeCNF φ
      rw [he, show decodeCNF [true] = none from rfl] at hd
      contradiction
    simp [satDec, bad]

end CSLibExtTest.Complexity.NPComplete.MaxBisectionUnitDiskHardness
