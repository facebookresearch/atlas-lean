/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedBounded
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Boundary cases of the reduction from SAT to bounded Hamiltonian partition

One polynomial-time map must distinguish an empty conjunction, a conjunction containing an
empty clause, and the empty bit string (not an encoding). The first two cases have no variables.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoHamiltonianSubgraphsUndirectedBounded

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    partitionIntoHamiltonianSubgraphsUndirectedBoundedDec (f (encodeCNF [])) = true ∧
    partitionIntoHamiltonianSubgraphsUndirectedBoundedDec (f (encodeCNF [[]])) = false ∧
    partitionIntoHamiltonianSubgraphsUndirectedBoundedDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_partitionIntoHamiltonianSubgraphsUndirectedBounded
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← he, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← he, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← he]
    exact satDec_of_decodeCNF_eq_none rfl
