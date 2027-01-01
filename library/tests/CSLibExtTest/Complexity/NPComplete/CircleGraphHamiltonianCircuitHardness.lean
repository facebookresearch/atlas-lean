/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuitHardness
import CSLibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuitMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to HAMILTONIAN CIRCUIT on circle graphs -/

namespace CSLibExtTest.Complexity.NPComplete.CircleGraphHamiltonianCircuitHardness

open MetaMathlibExt.Complexity.NPComplete.CircleGraphHamiltonianCircuit
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- Together with membership in NP, the reduction gives NP-completeness.
example : Cslib.Complexity.NPComplete circleGraphHamiltonianCircuitDec :=
  .mk circleGraphHamiltonianCircuit_mem_NP
    (.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_circleGraphHamiltonianCircuit)

-- One map accepts a satisfiable formula and rejects a contradictory one, the empty clause and a
-- bit string that encodes no formula.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    circleGraphHamiltonianCircuitDec
      (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    circleGraphHamiltonianCircuitDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    circleGraphHamiltonianCircuitDec (f (encodeCNF [[]])) = false ∧
    circleGraphHamiltonianCircuitDec (f [true]) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_circleGraphHamiltonianCircuit
  refine ⟨f, hp, ?_, ?_, ?_, ?_⟩ <;> rw [← hf]
  · exact (satDec_encodeCNF _).mpr ⟨fun i => decide (i = 1), by simp⟩
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.CircleGraphHamiltonianCircuitHardness
