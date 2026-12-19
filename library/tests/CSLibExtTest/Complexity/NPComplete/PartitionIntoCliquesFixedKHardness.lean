/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesFixedKHardness

/-!
# Tests for the SAT reduction to PARTITION INTO CLIQUES for every fixed K ≥ 3

Checks the proved reduction signature at general `k ≥ 3` and at concrete bounds `k = 3, 4, 5`,
verifies that the reduction distinguishes satisfiable, unsatisfiable, and undecodable SAT inputs,
and exercises boundary instances of `partitionIntoCliquesFixedKDec k`.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesFixedKHardness

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesFixedK
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques
  (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.CookLevin

-- The proved theorem, in the exact form of the retired wanted statement.
example (k : ℕ) (hk : 3 ≤ k) :
    Cslib.Complexity.PolyManyOneRed satDec (partitionIntoCliquesFixedKDec k) :=
  satDec_polyManyOneRed_partitionIntoCliquesFixedK k hk

example : Cslib.Complexity.PolyManyOneRed satDec (partitionIntoCliquesFixedKDec 3) :=
  satDec_polyManyOneRed_partitionIntoCliquesFixedK 3 le_rfl

example : Cslib.Complexity.PolyManyOneRed satDec (partitionIntoCliquesFixedKDec 4) :=
  satDec_polyManyOneRed_partitionIntoCliquesFixedK 4 (by decide)

example : Cslib.Complexity.PolyManyOneRed satDec (partitionIntoCliquesFixedKDec 5) :=
  satDec_polyManyOneRed_partitionIntoCliquesFixedK 5 (by decide)

-- Concrete SAT inputs: satisfiable, unsatisfiable, and undecodable.
@[expose] public def satFormula : CNF := [[(0, true), (1, false)], [(0, false), (1, true)]]

@[expose] public def unsatFormula : CNF := [[(0, true)], [(0, false)]]

public theorem satFormula_satisfiable : CNFSat satFormula := by
  refine ⟨fun _ => true, fun c hc => ?_⟩
  simp only [satFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨0, true, by simp, rfl⟩
  · exact ⟨1, true, by simp, rfl⟩

public theorem unsatFormula_unsatisfiable : ¬ CNFSat unsatFormula := by
  rintro ⟨v, hv⟩
  have ht := hv [(0, true)] (by simp [unsatFormula])
  have hf := hv [(0, false)] (by simp [unsatFormula])
  simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
  obtain ⟨_, _, ⟨rfl, rfl⟩, ht⟩ := ht
  obtain ⟨_, _, ⟨rfl, rfl⟩, hf⟩ := hf
  simp_all

public theorem sat_encoded_accepted : satDec (encodeCNF satFormula) = true := by
  classical
  have hx : encodeCNF satFormula ∈ SATLang := ⟨satFormula, rfl, satFormula_satisfiable⟩
  simp only [satDec, ite_eq_left hx]

public theorem unsat_encoded_rejected : satDec (encodeCNF unsatFormula) = false := by
  classical
  have hnot : ¬ IsSATEncoded (encodeCNF unsatFormula) := by
    rintro ⟨φ, he, hφ⟩
    exact unsatFormula_unsatisfiable (encodeCNF_injective he ▸ hφ)
  simp [satDec, SATLang, hnot]

public theorem sat_undecodable_rejected : satDec [] = false := by
  classical
  have hnot : ¬ IsSATEncoded [] := by
    rintro ⟨φ, he, _⟩
    have hd := decodeCNF_encodeCNF φ
    rw [he] at hd
    simp [decodeCNF, decodeCNFAux, readUnaryLength] at hd
  simp [satDec, SATLang, hnot]

-- For every fixed k ≥ 3, the reduction separates yes, no, and undecodable inputs.
example (k : ℕ) (hk : 3 ≤ k) :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      partitionIntoCliquesFixedKDec k (f (encodeCNF satFormula)) = true ∧
      partitionIntoCliquesFixedKDec k (f (encodeCNF unsatFormula)) = false ∧
      partitionIntoCliquesFixedKDec k (f []) = false := by
  obtain ⟨f, hf, hcorrect⟩ := satDec_polyManyOneRed_partitionIntoCliquesFixedK k hk
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hcorrect]; exact sat_encoded_accepted
  · rw [← hcorrect]; exact unsat_encoded_rejected
  · rw [← hcorrect]; exact sat_undecodable_rejected

-- Boundary instances of `partitionIntoCliquesFixedKDec`: edgeless graphs on `n` vertices.
private theorem edgeless_wellFormed {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    WellFormed k (n, [], k) :=
  ⟨⟨⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩, hk, hn⟩, rfl⟩

-- Three isolated vertices partition into 3 singleton cliques.
example : partitionIntoCliquesFixedKDec 3 (bitEncode ((3, [], 3) : PartitionIntoCliquesInstance)) =
    true := by
  have hw := edgeless_wellFormed (k := 3) (n := 3) (by decide) le_rfl
  have hf : PartitionIntoCliquesFeasible (3, [], 3) :=
    ⟨3, le_rfl, id, fun j u hu v hv huv => by
      simp only [Set.mem_ofPred_eq, id_eq] at hu hv
      exact absurd (hu.trans hv.symm) huv⟩
  simp [partitionIntoCliquesFixedKDec, bitDecode_bitEncode, hw, hf]

-- Four isolated vertices cannot partition into 3 cliques (pigeonhole), but do partition into 4.
example : partitionIntoCliquesFixedKDec 3 (bitEncode ((4, [], 3) : PartitionIntoCliquesInstance)) =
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
  simp [partitionIntoCliquesFixedKDec, bitDecode_bitEncode, hnf]

example : partitionIntoCliquesFixedKDec 4 (bitEncode ((4, [], 4) : PartitionIntoCliquesInstance)) =
    true := by
  have hw := edgeless_wellFormed (k := 4) (n := 4) (by decide) le_rfl
  have hf : PartitionIntoCliquesFeasible (4, [], 4) :=
    ⟨4, le_rfl, id, fun j u hu v hv huv => by
      simp only [Set.mem_ofPred_eq, id_eq] at hu hv
      exact absurd (hu.trans hv.symm) huv⟩
  simp [partitionIntoCliquesFixedKDec, bitDecode_bitEncode, hw, hf]

-- Degenerate bound `n < k` is rejected even for a complete graph.
example : partitionIntoCliquesFixedKDec 4
    (bitEncode ((3, [(0, 1), (0, 2), (1, 2)], 4) : PartitionIntoCliquesInstance)) = false := by
  have hnw : ¬ WellFormed 4 (3, [(0, 1), (0, 2), (1, 2)], 4) := fun h => absurd h.1.2.2 (by decide)
  simp [partitionIntoCliquesFixedKDec, bitDecode_bitEncode, hnw]

-- Undecodable empty bit string is rejected for every `k`.
example (k : ℕ) : partitionIntoCliquesFixedKDec k [] = false := by
  have h : bitDecode (α := PartitionIntoCliquesInstance) [] = none := rfl
  simp [partitionIntoCliquesFixedKDec, h]

#print axioms satDec_polyManyOneRed_partitionIntoCliquesFixedK

end CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesFixedKHardness
