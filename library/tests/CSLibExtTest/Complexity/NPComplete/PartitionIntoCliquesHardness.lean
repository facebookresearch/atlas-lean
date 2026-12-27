/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesHardness
import CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesFixedKHardness

/-!
# Tests for the SAT reduction to PARTITION INTO CLIQUES

Checks the proved reduction signature, verifies that the reduction separates satisfiable,
unsatisfiable, and undecodable SAT inputs (reusing the shared SAT fixtures from
`CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesFixedKHardness`), and exercises boundary
edgeless instances, degenerate bounds (`K = 0` and `n < K`), malformed edge lists (duplicate edges
and self-loops), and undecodable bit strings for `partitionIntoCliquesDec`.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesHardness

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.CookLevin
open CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesFixedKHardness
  (satFormula unsatFormula sat_encoded_accepted unsat_encoded_rejected sat_undecodable_rejected)

-- The proved theorem.
example : Cslib.Complexity.PolyManyOneRed satDec partitionIntoCliquesDec :=
  satDec_polyManyOneRed_partitionIntoCliques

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
