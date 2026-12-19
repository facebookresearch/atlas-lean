/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesHardness

/-!
# Tests for the SAT reduction to PARTITION INTO CLIQUES

Checks the proved reduction signature, verifies that the reduction separates satisfiable,
unsatisfiable, and undecodable SAT inputs, and exercises boundary and degenerate instances of
`partitionIntoCliquesDec`.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesHardness

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.CookLevin

-- The proved theorem, in the exact form of the retired wanted statement.
example : Cslib.Complexity.PolyManyOneRed satDec partitionIntoCliquesDec :=
  satDec_polyManyOneRed_partitionIntoCliques

-- Concrete SAT inputs: satisfiable, unsatisfiable, and undecodable.
private def satFormula : CNF := [[(0, true), (1, false)], [(0, false), (1, true)]]

private def unsatFormula : CNF := [[(0, true)], [(0, false)]]

private theorem satFormula_satisfiable : CNFSat satFormula := by
  refine ⟨fun _ => true, fun c hc => ?_⟩
  simp only [satFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨0, true, by simp, rfl⟩
  · exact ⟨1, true, by simp, rfl⟩

private theorem unsatFormula_unsatisfiable : ¬ CNFSat unsatFormula := by
  rintro ⟨v, hv⟩
  have ht := hv [(0, true)] (by simp [unsatFormula])
  have hf := hv [(0, false)] (by simp [unsatFormula])
  simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
  obtain ⟨_, _, ⟨rfl, rfl⟩, ht⟩ := ht
  obtain ⟨_, _, ⟨rfl, rfl⟩, hf⟩ := hf
  simp_all

private theorem sat_encoded_accepted : satDec (encodeCNF satFormula) = true := by
  classical
  have hx : encodeCNF satFormula ∈ SATLang := ⟨satFormula, rfl, satFormula_satisfiable⟩
  simp only [satDec, ite_eq_left hx]

private theorem unsat_encoded_rejected : satDec (encodeCNF unsatFormula) = false := by
  classical
  have hnot : ¬ IsSATEncoded (encodeCNF unsatFormula) := by
    rintro ⟨φ, he, hφ⟩
    exact unsatFormula_unsatisfiable (encodeCNF_injective he ▸ hφ)
  simp [satDec, SATLang, hnot]

private theorem sat_undecodable_rejected : satDec [] = false := by
  classical
  have hnot : ¬ IsSATEncoded [] := by
    rintro ⟨φ, he, _⟩
    have hd := decodeCNF_encodeCNF φ
    rw [he] at hd
    have hnil : decodeCNF [] = none := rfl
    rw [hnil] at hd
    cases hd
  simp [satDec, SATLang, hnot]

-- The reduction separates yes, no, and undecodable inputs.
example :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      partitionIntoCliquesDec (f (encodeCNF satFormula)) = true ∧
      partitionIntoCliquesDec (f (encodeCNF unsatFormula)) = false ∧
      partitionIntoCliquesDec (f []) = false := by
  obtain ⟨f, hf, hcorrect⟩ := satDec_polyManyOneRed_partitionIntoCliques
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hcorrect]; exact sat_encoded_accepted
  · rw [← hcorrect]; exact unsat_encoded_rejected
  · rw [← hcorrect]; exact sat_undecodable_rejected

-- Boundary instances of `partitionIntoCliquesDec`: edgeless graphs on `n` vertices.
private theorem edgeless_wellFormed {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    WellFormed (n, [], k) :=
  ⟨⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩, hk, hn⟩

-- Three isolated vertices partition into 3 singleton cliques.
example : partitionIntoCliquesDec (bitEncode ((3, [], 3) : PartitionIntoCliquesInstance)) =
    true := by
  have hw := edgeless_wellFormed (k := 3) (n := 3) (by decide) le_rfl
  have hf : PartitionIntoCliquesFeasible (3, [], 3) :=
    ⟨3, le_rfl, id, fun j u hu v hv huv => by
      simp only [Set.mem_ofPred_eq, id_eq] at hu hv
      exact absurd (hu.trans hv.symm) huv⟩
  simp [partitionIntoCliquesDec, bitDecode_bitEncode, hw, hf]

-- Four isolated vertices cannot partition into 3 cliques (pigeonhole), but do partition into 4.
example : partitionIntoCliquesDec (bitEncode ((4, [], 3) : PartitionIntoCliquesInstance)) =
    false := by
  have hnf : ¬ PartitionIntoCliquesFeasible (4, [], 3) := by
    rintro ⟨m, hm, c, hc⟩
    have hlt : Fintype.card (Fin m) < Fintype.card (Fin 4) := by
      simp only [Fintype.card_fin]
      change m ≤ 3 at hm
      omega
    obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt c hlt
    have hadj := hc (c u) rfl heq.symm huv
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hadj
  simp [partitionIntoCliquesDec, bitDecode_bitEncode, hnf]

example : partitionIntoCliquesDec (bitEncode ((4, [], 4) : PartitionIntoCliquesInstance)) =
    true := by
  have hw := edgeless_wellFormed (k := 4) (n := 4) (by decide) le_rfl
  have hf : PartitionIntoCliquesFeasible (4, [], 4) :=
    ⟨4, le_rfl, id, fun j u hu v hv huv => by
      simp only [Set.mem_ofPred_eq, id_eq] at hu hv
      exact absurd (hu.trans hv.symm) huv⟩
  simp [partitionIntoCliquesDec, bitDecode_bitEncode, hw, hf]

-- Degenerate bounds `K = 0` and `n < K` are rejected.
example : partitionIntoCliquesDec (bitEncode ((0, [], 0) : PartitionIntoCliquesInstance)) =
    false := by
  have hnw : ¬ WellFormed (0, [], 0) := fun h => absurd h.2.1 (by decide)
  simp [partitionIntoCliquesDec, bitDecode_bitEncode, hnw]

example : partitionIntoCliquesDec (bitEncode ((1, [], 0) : PartitionIntoCliquesInstance)) =
    false := by
  have hnw : ¬ WellFormed (1, [], 0) := fun h => absurd h.2.1 (by decide)
  simp [partitionIntoCliquesDec, bitDecode_bitEncode, hnw]

example : partitionIntoCliquesDec
    (bitEncode ((3, [(0, 1), (0, 2), (1, 2)], 4) : PartitionIntoCliquesInstance)) = false := by
  have hnw : ¬ WellFormed (3, [(0, 1), (0, 2), (1, 2)], 4) := fun h => absurd h.2.2 (by decide)
  simp [partitionIntoCliquesDec, bitDecode_bitEncode, hnw]

-- Malformed edge lists (duplicate edges and self-loops) are rejected.
example : partitionIntoCliquesDec
    (bitEncode ((2, [(0, 1), (0, 1)], 1) : PartitionIntoCliquesInstance)) = false := by
  have hnw : ¬ WellFormed (2, [(0, 1), (0, 1)], 1) := by unfold WellFormed; decide
  simp [partitionIntoCliquesDec, bitDecode_bitEncode, hnw]

example : partitionIntoCliquesDec
    (bitEncode ((1, [(0, 0)], 1) : PartitionIntoCliquesInstance)) = false := by
  have hnw : ¬ WellFormed (1, [(0, 0)], 1) := by unfold WellFormed; decide
  simp [partitionIntoCliquesDec, bitDecode_bitEncode, hnw]

-- Undecodable bit strings are rejected.
example : partitionIntoCliquesDec [] = false := by
  have h : bitDecode (α := PartitionIntoCliquesInstance) [] = none := rfl
  simp [partitionIntoCliquesDec, h]

example : partitionIntoCliquesDec [true] = false := by
  have h : bitDecode (α := PartitionIntoCliquesInstance) [true] = none := rfl
  simp [partitionIntoCliquesDec, h]

#print axioms satDec_polyManyOneRed_partitionIntoCliques

end CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesHardness
