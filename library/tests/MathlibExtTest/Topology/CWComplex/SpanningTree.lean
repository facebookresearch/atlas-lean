/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CWComplex.SpanningTree

open Set Topology Topology.CWComplex

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
  (hC : IsConnected (skeleton C 1 : Set X))

-- Starting with no edges gives actual one-cells and unique simple paths between vertices.
example : ∃ A : Subcomplex C, A.I 0 = univ ∧
    ∀ u v : (OneSkeletonGraph C).vertexSet,
      ∃! p : ((OneSkeletonGraph C).restrict (A.I 1)).toSimpleGraph.Walk u v, p.IsPath := by
  let G := OneSkeletonGraph C
  have hs : (G.restrict ∅).Simple := by
    refine @Graph.Simple.mk _ _ _ ⟨fun e v h ↦ h.1.elim⟩ ?_
    intro e f u v he
    exact he.1.elim
  have hb : (G.restrict ∅).toSimpleGraph = ⊥ := by
    ext u v
    constructor
    · rintro ⟨_, e, he, _⟩
      exact he.elim
    · rintro ⟨⟩
  obtain ⟨A, hv, _, _, _, ht⟩ := exists_spanningTree_subcomplex hC ∅ hs
    (hb ▸ SimpleGraph.isAcyclic_bot)
  exact ⟨A, hv, ht.existsUnique_path⟩

-- If a particular parallel edge was prescribed, the output keeps it and omits its competitor.
example (D : Set (cell C 1)) (hs : ((OneSkeletonGraph C).restrict D).Simple)
    (ht : ((OneSkeletonGraph C).restrict D).toSimpleGraph.IsAcyclic)
    {e f : cell C 1} {u v : cell C 0} (he : e ∈ D) (hne : e ≠ f)
    (hu : (OneSkeletonGraph C).IsLink e u v) (hv : (OneSkeletonGraph C).IsLink f u v) :
    ∃ A : Subcomplex C, e ∈ A.I 1 ∧ f ∉ A.I 1 ∧
      ((OneSkeletonGraph C).restrict (A.I 1)).toSimpleGraph.IsTree := by
  obtain ⟨A, _, hD, _, hsimple, htree⟩ := exists_spanningTree_subcomplex hC D hs ht
  refine ⟨A, hD he, fun hf ↦ hne ?_, htree⟩
  exact Graph.IsLink.eq (G := (OneSkeletonGraph C).restrict (A.I 1)) ⟨hD he, hu⟩ ⟨hf, hv⟩
