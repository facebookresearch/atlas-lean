/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LineGraphHamiltonianCircuitHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to HAMILTONIAN CIRCUIT on line graphs -/

open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianCircuit

example : NPHard lineGraphHamiltonianCircuitDec :=
  .of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_lineGraphHamiltonianCircuit

-- One polynomial-time map accepts the empty formula and a formula that needs a true and a false
-- variable, and rejects an empty clause, opposite unit clauses and every malformed bit string.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    lineGraphHamiltonianCircuitDec (f (encodeCNF [])) = true ∧
    lineGraphHamiltonianCircuitDec (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    lineGraphHamiltonianCircuitDec (f (encodeCNF [[(0, true)], []])) = false ∧
    lineGraphHamiltonianCircuitDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    ∀ x, decodeCNF x = none → lineGraphHamiltonianCircuitDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_lineGraphHamiltonianCircuit
  refine ⟨f, hf, ?_⟩
  simp only [← h]
  refine ⟨?_, ?_, ?_, ?_, fun x => satDec_of_decodeCNF_eq_none⟩
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · exact (satDec_encodeCNF _).mpr ⟨fun v => decide (v = 1), by simp⟩
  all_goals
    rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
