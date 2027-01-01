/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnectedSatDecPolyManyOneRedHamiltonianCircuitLocallyConnected
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to HAMILTONIAN CIRCUIT on locally connected graphs

With SAT NP-hard, the reduction makes the problem NP-hard. One polynomial-time map must send the
empty conjunction to a yes-instance, and a conjunction with an empty clause and the empty bit
string (which encodes no formula) to no-instances.
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitLocallyConnected

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitLocallyConnected
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

/-- **HAMILTONIAN CIRCUIT on locally connected graphs is NP-hard.** Every problem in NP reduces
to it, via SAT. -/
theorem hamiltonianCircuitLocallyConnected_npHard
    (L : MetaMathlibExt.ComplexityTheory.DecisionProblem)
    (hL : L ∈ MetaMathlibExt.ComplexityTheory.NP) :
    Cslib.Complexity.PolyManyOneRed L hamiltonianCircuitLocallyConnectedDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.CookLevin.Hardness.satDec_npHard L hL)
    satDec_polyManyOneRed_hamiltonianCircuitLocallyConnected

-- The empty conjunction, a single empty clause, and an undecodable word, under one map.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    hamiltonianCircuitLocallyConnectedDec (f (encodeCNF [])) = true ∧
    hamiltonianCircuitLocallyConnectedDec (f (encodeCNF [[]])) = false ∧
    hamiltonianCircuitLocallyConnectedDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_hamiltonianCircuitLocallyConnected
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, Ne, satDec_encodeCNF]
  refine ⟨⟨fun _ => false, by simp⟩, ?_, satDec_of_decodeCNF_eq_none rfl⟩
  rintro ⟨σ, hσ⟩
  simpa using hσ [] (by simp)

end CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitLocallyConnected
