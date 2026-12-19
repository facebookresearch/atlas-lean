/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumSnpRemovalHardness

/-!
# Tests for the SAT reduction to MINIMUM SNP REMOVAL

Checks the following cases of `minimumSnpRemovalDec` and `satDec_polyManyOneRed_minimumSnpRemoval`:
* an empty matrix `(0, [], 0)` is accepted;
* a single-column two-row conflict `(1, [[0], [1]], 0)` is accepted (its conflict graph is `K₂`);
* a three-column triangle `(3, [[0, 2, 0], [1, 0, 2], [2, 1, 1]], 0)` is rejected at `K = 0` and
  accepted at `K = 1` (removing column `0` breaks the triangle);
* malformed row length `(2, [[0]], 0)`, out-of-range entry `(1, [[3]], 0)`, and the undecodable
  bitstring `[true]` are rejected;
* the polynomial-time reduction `satDec_polyManyOneRed_minimumSnpRemoval` distinguishes a
  satisfiable CNF formula, an unsatisfiable CNF formula, and the undecodable SAT bitstring `[]`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumSnpRemovalHardness

open MetaMathlibExt.Complexity.NPComplete.MinimumSnpRemoval
open MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection (MinimumErrorCorrectionInstance)
open MetaMathlibExt.Complexity.NPComplete.MinimumFragmentRemoval (fragmentConflictGraph)
open MetaMathlibExt.BitstringEncoding Cslib.CookLevin

private theorem empty_accepted :
    minimumSnpRemovalDec (bitEncode ((0, [], 0) : MinimumErrorCorrectionInstance)) = true := by
  classical
  simp only [minimumSnpRemovalDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by intro r hr; simp at hr, ∅, by simp, ⟨SimpleGraph.Coloring.mk (fun r => r.elim0) ?_⟩⟩
  intro a; exact a.elim0

private theorem single_col_k2_accepted :
    minimumSnpRemovalDec (bitEncode ((1, [[0], [1]], 0) : MinimumErrorCorrectionInstance)) =
      true := by
  classical
  simp only [minimumSnpRemovalDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide,
    ∅, by simp, ⟨SimpleGraph.Coloring.mk (fun r => if r.1 = 0 then 0 else 1) ?_⟩⟩
  intro a b hab
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab.ne
  · decide
  · decide
  · exact absurd rfl hab.ne

private def triangleInst (k : ℕ) : MinimumErrorCorrectionInstance :=
  (3, [[0, 2, 0], [1, 0, 2], [2, 1, 1]], k)

private theorem triangle_zero_rejected :
    minimumSnpRemovalDec (bitEncode (triangleInst 0)) = false := by
  classical
  simp only [minimumSnpRemovalDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, C, hC, ⟨col⟩⟩
  have hCe : C = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hC)
  subst hCe
  have h01 : (fragmentConflictGraph (removeColumns (triangleInst 0) ∅)).Adj
      ⟨0, by decide⟩ ⟨1, by decide⟩ :=
    ⟨by decide, Or.inl ⟨⟨0, by decide⟩, Or.inl ⟨by decide, by decide⟩⟩⟩
  have h12 : (fragmentConflictGraph (removeColumns (triangleInst 0) ∅)).Adj
      ⟨1, by decide⟩ ⟨2, by decide⟩ :=
    ⟨by decide, Or.inl ⟨⟨1, by decide⟩, Or.inl ⟨by decide, by decide⟩⟩⟩
  have h02 : (fragmentConflictGraph (removeColumns (triangleInst 0) ∅)).Adj
      ⟨0, by decide⟩ ⟨2, by decide⟩ :=
    ⟨by decide, Or.inl ⟨⟨2, by decide⟩, Or.inl ⟨by decide, by decide⟩⟩⟩
  have c01 : (col ⟨0, by decide⟩).1 ≠ (col ⟨1, by decide⟩).1 :=
    fun h => col.valid h01 (Fin.ext h)
  have c12 : (col ⟨1, by decide⟩).1 ≠ (col ⟨2, by decide⟩).1 :=
    fun h => col.valid h12 (Fin.ext h)
  have c02 : (col ⟨0, by decide⟩).1 ≠ (col ⟨2, by decide⟩).1 :=
    fun h => col.valid h02 (Fin.ext h)
  have h0 := (col ⟨0, by decide⟩).isLt
  have h1 := (col ⟨1, by decide⟩).isLt
  have h2 := (col ⟨2, by decide⟩).isLt
  omega

private theorem triangle_one_accepted :
    minimumSnpRemovalDec (bitEncode (triangleInst 1)) = true := by
  classical
  simp only [minimumSnpRemovalDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by intro r hr; simp [triangleInst] at hr; rcases hr with rfl | rfl | rfl <;> decide,
    ({⟨0, by decide⟩} : Finset (Fin 3)), by simp [triangleInst],
    ⟨SimpleGraph.Coloring.mk (fun r => if r.1 = 2 then 1 else 0) ?_⟩⟩
  intro a b hab
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab.ne
  · exfalso
    rcases hab.2 with ⟨c, hc⟩ | ⟨c, hc⟩ <;> (fin_cases c <;> simp [removeColumns, triangleInst,
      MetaMathlibExt.Complexity.NPComplete.MinimumFragmentRemoval.ConflictAt] at hc)
  · decide
  · exfalso
    rcases hab.2 with ⟨c, hc⟩ | ⟨c, hc⟩ <;> (fin_cases c <;> simp [removeColumns, triangleInst,
      MetaMathlibExt.Complexity.NPComplete.MinimumFragmentRemoval.ConflictAt] at hc)
  · exact absurd rfl hab.ne
  · decide
  · decide
  · decide
  · exact absurd rfl hab.ne

private theorem malformed_length_rejected :
    minimumSnpRemovalDec (bitEncode ((2, [[0]], 0) : MinimumErrorCorrectionInstance)) = false := by
  classical
  simp only [minimumSnpRemovalDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  have := (hw [0] (by simp)).1
  simp at this

private theorem malformed_entry_rejected :
    minimumSnpRemovalDec (bitEncode ((1, [[3]], 0) : MinimumErrorCorrectionInstance)) = false := by
  classical
  simp only [minimumSnpRemovalDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, -⟩
  have := (hw [3] (by simp)).2 3 (by simp)
  omega

private theorem undecodable_rejected : minimumSnpRemovalDec [true] = false := by
  have h : bitDecode (α := MinimumErrorCorrectionInstance) [true] = none := rfl
  simp [minimumSnpRemovalDec, h]

private def satFormula : CNF := [[(0, true), (1, false)], [(0, false), (1, true)]]

private def unsatFormula : CNF := [[(0, true)], [(0, false)]]

private theorem reduction_distinguishes_inputs :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      minimumSnpRemovalDec (f (encodeCNF satFormula)) = true ∧
      minimumSnpRemovalDec (f (encodeCNF unsatFormula)) = false ∧
      minimumSnpRemovalDec (f []) = false := by
  classical
  obtain ⟨f, hf, hcorrect⟩ := satDec_polyManyOneRed_minimumSnpRemoval
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hcorrect]
    have hsat : CNFSat satFormula := by
      refine ⟨fun _ => true, fun c hc => ?_⟩
      simp only [satFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨0, true, by simp, rfl⟩
      · exact ⟨1, true, by simp, rfl⟩
    have hx : encodeCNF satFormula ∈ SATLang := ⟨satFormula, rfl, hsat⟩
    simp only [satDec, ite_eq_left hx]
  · rw [← hcorrect]
    have hunsat : ¬ CNFSat unsatFormula := by
      rintro ⟨v, hv⟩
      have ht := hv [(0, true)] (by simp [unsatFormula])
      have hf := hv [(0, false)] (by simp [unsatFormula])
      simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
      obtain ⟨_, _, ⟨rfl, rfl⟩, ht⟩ := ht
      obtain ⟨_, _, ⟨rfl, rfl⟩, hf⟩ := hf
      simp_all
    have hnot : ¬ IsSATEncoded (encodeCNF unsatFormula) := by
      rintro ⟨φ, he, hφ⟩
      exact hunsat (encodeCNF_injective he ▸ hφ)
    simp [satDec, SATLang, hnot]
  · rw [← hcorrect]
    have hnot : ¬ IsSATEncoded [] := by
      rintro ⟨φ, he, _⟩
      have hd := decodeCNF_encodeCNF φ
      rw [he] at hd
      simp [decodeCNF, decodeCNFAux, readUnaryLength] at hd
    simp [satDec, SATLang, hnot]

end CSLibExtTest.Complexity.NPComplete.MinimumSnpRemovalHardness
