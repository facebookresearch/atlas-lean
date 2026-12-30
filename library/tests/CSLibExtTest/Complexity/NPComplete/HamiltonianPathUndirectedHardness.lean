/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected

open MetaMathlibExt.BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec hamiltonianPathUndirectedDec :=
  satDec_polyManyOneRed_hamiltonianPathUndirected

-- A single vertex needs no edges.
example : hamiltonianPathUndirectedDec (bitEncode ((1, []) : HamiltonianPathUndirectedInstance)) =
    true := by
  simp only [hamiltonianPathUndirectedDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, [0], by simp, rfl, ?_, ?_⟩
  · intro v
    exact List.mem_singleton.mpr (Subsingleton.elim _ _)
  · intro j hj
    simp at hj

-- An edge can be traversed in either direction, but listing both directions is malformed.
example : (Graph (2, [(1, 0)])).Adj 0 1 := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  decide

example : hamiltonianPathUndirectedDec
    (bitEncode ((2, [(0, 1), (1, 0)]) : HamiltonianPathUndirectedInstance)) = false := by
  have h : ¬ WellFormed (2, [(0, 1), (1, 0)]) := by unfold WellFormed; decide
  simp [hamiltonianPathUndirectedDec, h]

-- No edge can connect the two distinct vertices.
example : ¬ HamiltonianPathUndirectedFeasible (2, []) := by
  rintro ⟨p, _, hl, _, ha⟩
  have h := ha 0 (by rw [hl]; decide)
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

example : hamiltonianPathUndirectedDec [] = false := by
  have h : bitDecode (α := HamiltonianPathUndirectedInstance) [] = none := rfl
  simp [hamiltonianPathUndirectedDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathBetweenTwoPoints

open Cslib.Complexity.Karp

-- The same reduction accepts the empty cover of the empty graph, but rejects size one,
-- an extra adjacency bit, and a missing header.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    hamiltonianPathBetweenTwoPointsDec (f (encodeKG 0 0 [])) = true ∧
    hamiltonianPathBetweenTwoPointsDec (f noKG) = false ∧
    hamiltonianPathBetweenTwoPointsDec (f (encodeKG 0 0 [false])) = false ∧
    hamiltonianPathBetweenTwoPointsDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := vertexCoverDec_polyManyOneRed_hamiltonianPathBetweenTwoPoints
  refine ⟨f, hf, ?_⟩
  simp only [← h, vertexCoverDec_noKG, true_and]
  unfold vertexCoverDec
  refine ⟨kgDec_encodeKG_eq_true.mpr ⟨rfl, ∅, rfl, ?_⟩, ?_, kgDec_of_decodeKG_eq_none rfl⟩
  · intro v
    exact Fin.elim0 v
  · rw [Bool.eq_false_iff, ne_eq, kgDec_encodeKG_eq_true]
    exact fun h => absurd h.1 (by decide)

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathBetweenTwoPoints
