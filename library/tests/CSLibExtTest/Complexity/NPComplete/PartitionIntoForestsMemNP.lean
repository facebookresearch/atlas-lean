/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartitionIntoForestsMemNP

/-!
# Certificates for edgeless graphs

The number of isolated vertices need not be polynomial in the bit length. The same verifier
must handle every positive vertex count and reject a zero block bound even without edges.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoForestsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoForests

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧ ∀ n : ℕ, ∀ K : ℕ,
      (∃ w : List Bool, w.length ≤ p.eval
        (bitEncode ((n, [], K) : PartitionIntoForestsInstance)).length ∧
        V (bitEncode ((n, [], K) : PartitionIntoForestsInstance), w) = true) ↔
      0 < K ∧ K ≤ n := by
  classical
  obtain ⟨p, V, hV, h⟩ := partitionIntoForests_mem_NP
  refine ⟨p, V, hV, fun n K => ?_⟩
  rw [← h]
  simp only [partitionIntoForestsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨fun a => a.1.2, fun hk => ⟨by simp [WellFormed, hk.1, hk.2], ?_⟩⟩
  refine ⟨1, hk.1, fun _ => 0, fun j => ?_⟩
  have he : Graph (n, [], K) = ⊥ := by
    ext
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  rw [he]
  exact (SimpleGraph.isAcyclic_bot).induce _

end CSLibExtTest.Complexity.NPComplete.PartitionIntoForestsMemNP
