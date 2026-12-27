/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphsSatDecPolyManyOneRedHamiltonianCircuitChordalGraphs
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT to HAMILTONIAN CIRCUIT on chordal graphs

As in the test of `PartitionIntoHamiltonianSubgraphsUndirectedBounded`, use a single
polynomial-time map for all the cases. The empty conjunction exercises the one-vertex
PATH instance. Also check a formula with a variable, inconsistent unit clauses and all
malformed SAT encodings.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitChordalGraphs

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    hamiltonianCircuitChordalGraphsDec (f (encodeCNF [])) = true ∧
    hamiltonianCircuitChordalGraphsDec (f (encodeCNF [[(0, false)]])) = true ∧
    hamiltonianCircuitChordalGraphsDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    ∀ x, decodeCNF x = none → hamiltonianCircuitChordalGraphsDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_hamiltonianCircuitChordalGraphs
  refine ⟨f, hf, ?_, ?_, ?_, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
