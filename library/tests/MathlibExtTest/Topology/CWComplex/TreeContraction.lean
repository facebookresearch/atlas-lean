/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CWComplex.TreeContraction
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open Set Topology Topology.CWComplex

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

-- Postcomposition contracts any map from the tree to its value at the chosen vertex,
-- still relative to that vertex. An unbased nullhomotopy alone would not give this test.
example (hd : ∀ n, IsEmpty (cell C (n + 2))) [(OneSkeletonGraph C).Simple]
    (hT : (OneSkeletonGraph C).toSimpleGraph.IsTree) (v : cell C 0)
    {Y : Type*} [TopologicalSpace Y] (f : C(C, Y)) :
    let x : C := ⟨RelCWComplex.map 0 v ![], closedCell_subset_complex 0 v
      (by simp [closedCell_zero_eq_singleton])⟩
    Nonempty (f.HomotopyRel (.const C (f x)) {x}) := by
  obtain ⟨H⟩ := exists_contraction_to_vertex_of_isTree hd hT v
  exact ⟨H.compContinuousMap f⟩

-- No two path classes with the same endpoints in a spanning tree can differ.
example (A : Subcomplex C) (hv : A.I 0 = univ) (hd : ∀ n, A.I (n + 2) = ∅)
    (hs : ((OneSkeletonGraph C).restrict (A.I 1)).Simple)
    (ht : ((OneSkeletonGraph C).restrict (A.I 1)).toSimpleGraph.IsTree)
    (u v : A) (p q : Path u v) : p.Homotopic q := by
  have := contractibleSpace_of_spanningTree A hv hd hs ht
  exact SimplyConnectedSpace.paths_homotopic p q
