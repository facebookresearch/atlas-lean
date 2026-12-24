/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PlanarDegreeTwoDirectedHamiltonianCircuitHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace CSLibExtTest.Complexity.NPComplete.PlanarDegreeTwoDirectedHamiltonianCircuitHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.PlanarDegreeTwoDirectedHamiltonianCircuit

-- The same map accepts the empty conjunction, rejects an empty clause, and rejects a
-- malformed encoding. These cases do not require any variable to occur.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    planarDegreeTwoDirectedHamiltonianCircuitDec (f (encodeCNF [])) = true ∧
    planarDegreeTwoDirectedHamiltonianCircuitDec (f (encodeCNF [[]])) = false ∧
    planarDegreeTwoDirectedHamiltonianCircuitDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_planarDegreeTwoDirectedHamiltonianCircuit
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨_, hs⟩
    simpa using hs [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.PlanarDegreeTwoDirectedHamiltonianCircuitHardness
