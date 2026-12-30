/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SimultaneousIncongruencesHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to SIMULTANEOUS INCONGRUENCES

Tests covered in this file:
- Exact public statement of `satDec_polyManyOneRed_simultaneousIncongruences`.
- Polynomial-time reduction preserves answers on the empty CNF (satisfiable), a satisfiable
  unit clause, the empty clause (unsatisfiable), a contradictory pair of unit clauses
  (unsatisfiable), and undecodable bitstrings (`[]` and `[true]`).
-/

namespace CSLibExtTest.Complexity.NPComplete.SimultaneousIncongruencesHardness

open MetaMathlibExt.Complexity.NPComplete.SimultaneousIncongruences
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

/-- Public statement check. -/
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec simultaneousIncongruencesDec :=
  satDec_polyManyOneRed_simultaneousIncongruences

/-- A single polynomial-time reduction distinguishes empty CNF, a satisfiable unit clause, the
empty clause, a contradictory two-clause CNF, and undecodable inputs `[]` and `[true]`. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    simultaneousIncongruencesDec (f (encodeCNF [])) = true ∧
    simultaneousIncongruencesDec (f (encodeCNF [[(0, true)]])) = true ∧
    simultaneousIncongruencesDec (f (encodeCNF [[]])) = false ∧
    simultaneousIncongruencesDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    simultaneousIncongruencesDec (f []) = false ∧
    simultaneousIncongruencesDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_simultaneousIncongruences
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h1 := hv [(0, true)] (by simp)
    have h2 := hv [(0, false)] (by simp)
    simp at h1 h2
    rw [h1] at h2
    simp at h2
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.SimultaneousIncongruencesHardness
