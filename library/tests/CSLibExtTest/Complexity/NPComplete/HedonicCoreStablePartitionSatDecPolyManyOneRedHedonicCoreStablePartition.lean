/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HedonicCoreStablePartitionSatDecPolyManyOneRedHedonicCoreStablePartition

/-!
# Concrete inputs to the hedonic game reduction

The same reduction accepts satisfiable formulas and rejects unsatisfiable or malformed inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace HedonicCoreStablePartitionSatDecPolyManyOneRedHedonicCoreStablePartition

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.HedonicCoreStablePartition

private theorem sat_code (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  classical
  simp [satDec, SATLang, IsSATEncoded, encodeCNF_injective.eq_iff]

/-- One polynomial-time map handles a satisfiable formula, contradictory unit clauses,
and a truncated formula encoding. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    hedonicCoreStablePartitionDec (f (encodeCNF [[(0, true)], [(1, true)]])) = true ∧
    hedonicCoreStablePartitionDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    hedonicCoreStablePartitionDec (f [true]) = false := by
  obtain ⟨f, hf, hc⟩ := satDec_polyManyOneRed_hedonicCoreStablePartition
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hc]
    exact (sat_code _).mpr ⟨fun _ => true, by simp⟩
  · rw [← hc, Bool.eq_false_iff, ne_eq, sat_code]
    rintro ⟨v, hv⟩
    have hp : v 0 = true := by simpa using hv [(0, true)] (by simp)
    have hn : v 0 = false := by simpa using hv [(0, false)] (by simp)
    simp [hp] at hn
  · rw [← hc]
    classical
    have hbad : ¬ IsSATEncoded [true] := by
      rintro ⟨φ, hφ, _⟩
      have h := decodeCNF_encodeCNF φ
      rw [hφ] at h
      cases h
    simp [satDec, SATLang, hbad]

end HedonicCoreStablePartitionSatDecPolyManyOneRedHedonicCoreStablePartition
end CSLibExtTest.Complexity.NPComplete
