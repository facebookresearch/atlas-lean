/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianPathBipartiteHardness

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianPathBipartite

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathBipartite
open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance Graph
  HamiltonianPathUndirectedFeasible)

-- Main reduction statement.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec hamiltonianPathBipartiteDec :=
  satDec_polyManyOneRed_hamiltonianPathBipartite

-- A single vertex is bipartite, well-formed, and has a Hamiltonian path.
example : hamiltonianPathBipartiteDec
    (bitEncode ((1, []) : HamiltonianPathUndirectedInstance)) = true := by
  simp only [hamiltonianPathBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by unfold HamiltonianPathUndirected.WellFormed; decide,
      ⟨SimpleGraph.Coloring.mk (fun _ => 0) (by
        intro a b hab
        simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hab)⟩⟩,
    [0], by simp, rfl, ?_, ?_⟩
  · intro v
    exact List.mem_singleton.mpr (Subsingleton.elim _ _)
  · intro j hj
    simp at hj

-- A 3-vertex path is bipartite, well-formed, and has a Hamiltonian path.
example : hamiltonianPathBipartiteDec
    (bitEncode ((3, [(0, 1), (1, 2)]) : HamiltonianPathUndirectedInstance)) = true := by
  simp only [hamiltonianPathBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by unfold HamiltonianPathUndirected.WellFormed; decide,
      ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) (by
        intro a b hab
        rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hab
        revert a b hab; decide)⟩⟩,
    [0, 1, 2], by decide, rfl, by decide, ?_⟩
  intro j hj
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  match j, hj with
  | 0, _ => decide +revert
  | 1, _ => decide +revert

-- A triangle has a Hamiltonian path but is not bipartite, so it is rejected.
example : hamiltonianPathBipartiteDec
    (bitEncode ((3, [(0, 1), (1, 2), (2, 0)]) : HamiltonianPathUndirectedInstance)) = false := by
  have hnb : ¬ (Graph (3, [(0, 1), (1, 2), (2, 0)])).IsBipartite := by
    rintro ⟨c⟩
    have h01 : c 0 ≠ c 1 := c.valid (by
      rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]; decide)
    have h12 : c 1 ≠ c 2 := c.valid (by
      rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]; decide)
    have h20 : c 2 ≠ c 0 := c.valid (by
      rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]; decide)
    have := c 0; have := c 1; have := c 2
    omega
  have hw : ¬ WellFormed (3, [(0, 1), (1, 2), (2, 0)]) := fun h => hnb h.2
  simp [hamiltonianPathBipartiteDec, hw]

-- Zero vertices is not well-formed.
example : hamiltonianPathBipartiteDec
    (bitEncode ((0, []) : HamiltonianPathUndirectedInstance)) = false := by
  have hw : ¬ WellFormed (0, []) := fun h => by
    have := h.1.1
    omega
  simp [hamiltonianPathBipartiteDec, hw]

-- Two isolated vertices are bipartite and well-formed, but have no Hamiltonian path.
example : hamiltonianPathBipartiteDec
    (bitEncode ((2, []) : HamiltonianPathUndirectedInstance)) = false := by
  have hnf : ¬ HamiltonianPathUndirectedFeasible (2, []) := by
    rintro ⟨p, _, hl, _, ha⟩
    have h := ha 0 (by rw [hl]; decide)
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h
  simp [hamiltonianPathBipartiteDec, hnf]

-- Listing both orientations of an edge is malformed.
example : hamiltonianPathBipartiteDec
    (bitEncode ((2, [(0, 1), (1, 0)]) : HamiltonianPathUndirectedInstance)) = false := by
  have hw : ¬ WellFormed (2, [(0, 1), (1, 0)]) := fun h => by
    have := h.1
    unfold HamiltonianPathUndirected.WellFormed at this
    exact absurd this (by decide)
  simp [hamiltonianPathBipartiteDec, hw]

-- Empty bitstring does not decode to an instance.
example : hamiltonianPathBipartiteDec [] = false := by
  have h : bitDecode (α := HamiltonianPathUndirectedInstance) [] = none := rfl
  simp [hamiltonianPathBipartiteDec, h]

end CSLibExtTest.Complexity.NPComplete.HamiltonianPathBipartite
