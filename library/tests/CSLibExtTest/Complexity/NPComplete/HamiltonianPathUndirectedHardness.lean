/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness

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
