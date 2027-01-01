/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LocallyConnectedHamiltonianCircuitHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction to locally connected Hamiltonian circuit -/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.LocallyConnectedHamiltonianCircuit

-- The same map handles a one-vertex directed path, a clause wider than the
-- three available terminals, an empty clause, and invalid encodings.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    locallyConnectedHamiltonianCircuitDec (f (encodeCNF [])) = true ∧
    locallyConnectedHamiltonianCircuitDec
      (f (encodeCNF [[(0, true), (1, true), (2, true), (3, true)]])) = true ∧
    locallyConnectedHamiltonianCircuitDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none → locallyConnectedHamiltonianCircuitDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_locallyConnectedHamiltonianCircuit
  refine ⟨f, hf, ?_, ?_, ?_, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
