/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartiteHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for SAT to MULTIPLE CHOICE MATCHING (bipartite, classes of at most 2 edges, K = |V|/2)

This file checks:
* the exact type of `satDec_polyManyOneRed_multipleChoiceMatchingBipartite` under both
  `Cslib.Complexity.PolyManyOneRed` and the historical alias `Cslib.CookLevin.PolyManyOneRed`;
* the NP-hardness consequence `Cslib.Complexity.NPHard multipleChoiceMatchingBipartiteDec`
  transferred from `Cslib.Complexity.CookLevin.Hardness.satDec_npHard`;
* preservation of acceptance and rejection on concrete SAT inputs: the empty formula `[]`, a
  satisfiable formula `[[(0, true), (1, false)]]`, an unsatisfiable formula
  `[[(0, true)], [(0, false)]]`, a formula containing an empty clause `[[]]`, the undecodable
  empty bit string `[]`, and the truncated undecodable bit string `[true]`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultipleChoiceMatchingBipartiteHardness

open MetaMathlibExt.Complexity.NPComplete.MultipleChoiceMatchingBipartite
open Cslib.CookLevin

-- Exact statement type.
example :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec multipleChoiceMatchingBipartiteDec :=
  satDec_polyManyOneRed_multipleChoiceMatchingBipartite

-- Same statement under the historical `Cslib.CookLevin` alias.
example :
    Cslib.CookLevin.PolyManyOneRed Cslib.CookLevin.satDec multipleChoiceMatchingBipartiteDec :=
  satDec_polyManyOneRed_multipleChoiceMatchingBipartite

/-- NP-hardness of the bipartite restriction, transferred from SAT. -/
private theorem bipartite_npHard : Cslib.Complexity.NPHard multipleChoiceMatchingBipartiteDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_multipleChoiceMatchingBipartite

private def emptyFormula : CNF := []
private def satFormula : CNF := [[(0, true), (1, false)]]
private def unsatFormula : CNF := [[(0, true)], [(0, false)]]
private def emptyClauseFormula : CNF := [[]]

private theorem emptyFormula_accepted : satDec (encodeCNF emptyFormula) = true := by
  classical
  have hx : encodeCNF emptyFormula ∈ SATLang :=
    ⟨emptyFormula, rfl, ⟨fun _ => false, fun _ hc => nomatch hc⟩⟩
  simp only [satDec, ite_eq_left hx]

private theorem satFormula_accepted : satDec (encodeCNF satFormula) = true := by
  classical
  have hx : encodeCNF satFormula ∈ SATLang :=
    ⟨satFormula, rfl, ⟨fun _ => true, fun c hc => by
      simp only [satFormula, List.mem_singleton] at hc
      subst hc
      exact ⟨0, true, by simp, rfl⟩⟩⟩
  simp only [satDec, ite_eq_left hx]

private theorem unsatFormula_rejected : satDec (encodeCNF unsatFormula) = false := by
  classical
  have hnot : ¬ IsSATEncoded (encodeCNF unsatFormula) := by
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    have ht := hv [(0, true)] (by simp [unsatFormula])
    have hf := hv [(0, false)] (by simp [unsatFormula])
    simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
    obtain ⟨_, _, ⟨rfl, rfl⟩, ht⟩ := ht
    obtain ⟨_, _, ⟨rfl, rfl⟩, hf⟩ := hf
    simp_all
  simp [satDec, SATLang, hnot]

private theorem emptyClauseFormula_rejected : satDec (encodeCNF emptyClauseFormula) = false := by
  classical
  have hnot : ¬ IsSATEncoded (encodeCNF emptyClauseFormula) := by
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    obtain ⟨_, _, hmem, _⟩ := hv [] (by simp [emptyClauseFormula])
    exact nomatch hmem
  simp [satDec, SATLang, hnot]

private theorem undecodable_rejected : satDec [] = false := by
  classical
  have hnot : ¬ IsSATEncoded [] := by
    rintro ⟨φ, he, _⟩
    have hd := decodeCNF_encodeCNF φ
    rw [he] at hd
    simp [decodeCNF, decodeCNFAux, readUnaryLength] at hd
  simp [satDec, SATLang, hnot]

private theorem truncated_rejected : satDec [true] = false := by
  classical
  have hnot : ¬ IsSATEncoded [true] := by
    rintro ⟨φ, he, _⟩
    have hd := decodeCNF_encodeCNF φ
    rw [he] at hd
    simp [decodeCNF, decodeCNFAux, readUnaryLength] at hd
  simp [satDec, SATLang, hnot]

/-- The reduction preserves acceptance and rejection on empty, satisfiable, unsatisfiable,
empty-clause, empty-bitstring, and truncated-bitstring inputs. -/
private theorem reduction_preserves_concrete_inputs :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      multipleChoiceMatchingBipartiteDec (f (encodeCNF emptyFormula)) = true ∧
      multipleChoiceMatchingBipartiteDec (f (encodeCNF satFormula)) = true ∧
      multipleChoiceMatchingBipartiteDec (f (encodeCNF unsatFormula)) = false ∧
      multipleChoiceMatchingBipartiteDec (f (encodeCNF emptyClauseFormula)) = false ∧
      multipleChoiceMatchingBipartiteDec (f []) = false ∧
      multipleChoiceMatchingBipartiteDec (f [true]) = false := by
  obtain ⟨f, hf, hEq⟩ := satDec_polyManyOneRed_multipleChoiceMatchingBipartite
  exact ⟨f, hf,
    (hEq _).symm.trans emptyFormula_accepted,
    (hEq _).symm.trans satFormula_accepted,
    (hEq _).symm.trans unsatFormula_rejected,
    (hEq _).symm.trans emptyClauseFormula_rejected,
    (hEq _).symm.trans undecodable_rejected,
    (hEq _).symm.trans truncated_rejected⟩

end CSLibExtTest.Complexity.NPComplete.MultipleChoiceMatchingBipartiteHardness
