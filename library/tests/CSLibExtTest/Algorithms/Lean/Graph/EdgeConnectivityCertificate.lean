/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.EdgeConnectivityCertificate

/-!
# Sparse k-edge-connectivity certificates and forest decompositions: tests
-/

namespace CSLibExtTest.Algorithms.Lean.Graph.EdgeConnectivityCertificate

open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.Lean.EdgeConnectivityCertificate

-- Deleting the first of two parallel edges between `0` and `1` leaves the second one and the edge
-- from `1` to `2`, with their input ordinals `1` and `2`.
example : validEdges (deleteEdges (⟨[⟨0, 1, 5⟩, ⟨0, 1, 7⟩, ⟨1, 2, 1⟩]⟩ : Graph 3)
      [⟨0, 0, 1, 5⟩]) =
    [⟨1, 0, 1, 7⟩, ⟨2, 1, 2, 1⟩] := by
  rw [validEdges_deleteEdges]
  decide

-- Two parallel edges: deleting both of them separates their ends.
example : edgeConnectivity ([⟨0, 0, 1, 5⟩, ⟨1, 0, 1, 7⟩] : List (WeightedEdge 2)) 0 1 ≤ 2 := by
  rw [edgeConnectivity_def]
  exact Nat.sInf_le ⟨[], List.nil_sublist _, rfl, by simp [Connected, ConnectedRev]⟩

-- The valid edges of a graph form a certificate of it for every `k`.
example (k : ℕ) (G : Graph 3) : IsEdgeConnectivityCertificate G k (validEdges G) :=
  (isEdgeConnectivityCertificate_iff G k _).2
    ⟨List.Sublist.refl _, fun _ _ _ => min_le_left _ _⟩

-- A graph with no edges has the forest decomposition into empty forests.
example : IsForestDecomposition (⟨[]⟩ : Graph 2) fun _ => [] := by
  refine (isForestDecomposition_iff _ _).2 fun i =>
    ⟨by simp, by simp [Acyclic, AcyclicRev], fun e he => ?_⟩
  change e ∈ validEdges (deleteEdges _ _) at he
  rw [validEdges_deleteEdges] at he
  simp [validEdges, validEdgesFrom] at he

-- The union of the first two forests of a sequence whose only nonempty forest is the first one.
example : forestUnion (fun i => if i = 0 then [(⟨0, 0, 1, 5⟩ : WeightedEdge 2)] else []) 2 =
    [⟨0, 0, 1, 5⟩] := by
  rw [forestUnion_def]
  decide

end CSLibExtTest.Algorithms.Lean.Graph.EdgeConnectivityCertificate
