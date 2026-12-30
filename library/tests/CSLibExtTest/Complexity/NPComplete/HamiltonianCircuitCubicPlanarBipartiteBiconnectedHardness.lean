/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBipartiteBiconnectedHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to cubic planar bipartite circuits

Use the same map on an empty conjunction, an empty clause, and undecodable inputs.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBipartiteBiconnected

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    hamiltonianCircuitCubicPlanarBipartiteBiconnectedDec (f (encodeCNF [])) = true ∧
    hamiltonianCircuitCubicPlanarBipartiteBiconnectedDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none →
      hamiltonianCircuitCubicPlanarBipartiteBiconnectedDec (f x) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_hamiltonianCircuitCubicPlanarBipartiteBiconnected
  refine ⟨f, hf, ?_, ?_, fun x hx => (he x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← he, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← he, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
