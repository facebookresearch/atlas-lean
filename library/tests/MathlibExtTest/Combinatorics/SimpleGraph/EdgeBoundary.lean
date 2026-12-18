/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for related pairs leaving a vertex set of a preconnected relation graph

* For the support `w_ij > 0` of a weight matrix with a preconnected support graph,
  `SimpleGraph.Preconnected.exists_rel_of_mem_of_notMem` gives an edge of positive weight leaving
  every set that contains one vertex and misses another.
* The weights `!![0, 1; 1, 0]` of one edge between the two vertices of `Fin 2` have a connected
  support, and the only positive weights leaving `{0}` join `0` and `1`.
-/

namespace MathlibExtTest.Combinatorics.EdgeBoundaryRel

open _root_.SimpleGraph

example {V : Type*} (W : V → V → ℝ) (hW : (fromRel fun i j => 0 < W i j).Preconnected)
    {s : Set V} {u v : V} (hu : u ∈ s) (hv : v ∉ s) :
    ∃ x ∈ s, ∃ y ∉ s, 0 < W x y ∨ 0 < W y x :=
  hW.exists_rel_of_mem_of_notMem hu hv

-- One edge of unit weight between the two vertices of `Fin 2`.
private def oneEdgeWeights : Fin 2 → Fin 2 → ℝ := !![0, 1; 1, 0]

private theorem oneEdgeWeights_support : (fromRel fun i j => 0 < oneEdgeWeights i j) = ⊤ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [oneEdgeWeights]

example : ∃ x ∈ ({0} : Set (Fin 2)), ∃ y ∉ ({0} : Set (Fin 2)),
    0 < oneEdgeWeights x y ∨ 0 < oneEdgeWeights y x := by
  have h : (fromRel fun i j => 0 < oneEdgeWeights i j).Preconnected := by
    rw [oneEdgeWeights_support]
    exact connected_top.preconnected
  exact h.exists_rel_of_mem_of_notMem (u := 0) (v := 1) (by simp) (by simp)

end MathlibExtTest.Combinatorics.EdgeBoundaryRel
