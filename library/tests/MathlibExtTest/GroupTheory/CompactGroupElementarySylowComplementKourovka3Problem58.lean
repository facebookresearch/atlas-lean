/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Topology.Homeomorph.Lemmas
import MathlibExt.GroupTheory.CompactGroupElementarySylowComplementKourovka3Problem58

open MathlibExt.GroupTheory.CompactGroupElementarySylowComplementKourovka3Problem58Wanted

example (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (h : HasElementaryAbelianSylowSubgroups G)
    (N : Subgroup G) [N.Normal] (hc : IsClosed (N : Set G)) :
    ∃ K : Subgroup G, IsClosed (K : Set G) ∧ Disjoint N K ∧ N ⊔ K = ⊤ := by
  obtain ⟨K, hk, e⟩ := compactElementarySylowNormalComplemented_holds G h N hc inferInstance
  exact ⟨K, hk, e.disjoint, e.sup_eq_top⟩

-- The unique factorization varies continuously with the element being factored.
example (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (h : HasElementaryAbelianSylowSubgroups G)
    (N : Subgroup G) [N.Normal] (hc : IsClosed (N : Set G)) :
    ∃ K : Subgroup G, IsHomeomorph (fun x : N × K => (x.1 : G) * (x.2 : G)) := by
  obtain ⟨K, hk, e⟩ := compactElementarySylowNormalComplemented_holds G h N hc inferInstance
  have : CompactSpace N := isCompact_iff_compactSpace.mp hc.isCompact
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk.isCompact
  refine ⟨K, isHomeomorph_iff_continuous_bijective.mpr ⟨?_, e⟩⟩
  exact (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
