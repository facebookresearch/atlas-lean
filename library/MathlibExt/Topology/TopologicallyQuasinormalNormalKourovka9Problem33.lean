/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Defs
import MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal.Induction

/-!
# Topologically quasinormal subgroups of connected locally compact groups

Every topologically quasinormal subgroup of a connected locally compact group is normal
(`topologicallyQuasinormalIsNormal_holds`).
-/

public section

open Topology
open MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal

namespace MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33Wanted

/--
Resolved true: Scheiderer proves the Kümmich-Scheerer conjecture that every topologically
quasinormal subgroup of a connected locally compact group is normal, the answer the Kourovka Archive
gives to 9.33 (whose printed hypothesis `closure (H X) = closure H * closure X` is a misprint of
`closure (H X) = closure (X H)`). Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems
in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved
Problems, Problem 9.33 (Yu. N. Mukhin; F. Kümmich, H. Scheerer); resolution: C. Scheiderer,
Topologisch quasinormale Untergruppen zusammenhängender lokalkompakter Gruppen, Monatsh. Math. 98
(1984), 75-81, Kourovka Archive, Problem 9.33: Yes, it is (Scheiderer); paper, abstract: every
topologically quasinormal subgroup of a connected locally compact group is normal (also zbMATH Zbl
0543.22003), https://doi.org/10.1007/BF01536910.
-/
theorem topologicallyQuasinormalIsNormal_holds : topologicallyQuasinormalIsNormal := by
  intro G _ _ _ _ _ _ Q hQ
  refine ⟨fun q hq g => ?_⟩
  by_contra hn
  -- a small compact normal subgroup separates the conjugate from `Q`
  have hu : (fun y : G => g * q * g⁻¹ * y) ⁻¹' (Q : Set G)ᶜ ∈ 𝓝 (1 : G) :=
    (hQ.1.isOpen_compl.preimage (continuous_const_mul _)).mem_nhds (by simpa)
  obtain ⟨D, hnD, hc, hd, ht⟩ := exists_compact_normal hu
  let π := QuotientGroup.mk' D
  have hD : IsClosed (D : Set G) := hc.isClosed
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective D
  have hcl : IsClosed ((Q.map π : Subgroup (G ⧸ D)) : Set (G ⧸ D)) :=
    QuotientGroup.isClosedMap_coe hc _ hQ.1
  have : ConnectedSpace (G ⧸ D) := hπ.connectedSpace QuotientGroup.continuous_mk
  have hR := normal_of_noSmallSubgroups
    (isTopologicallyQuasinormal_map hQ (f := π) QuotientGroup.continuous_mk hπ)
  have hx : π (g * q * g⁻¹) ∈ (Q.map π).topologicalClosure := by
    rw [map_mul, map_mul, map_inv]
    exact hR.conj_mem _ ((Q.map π).le_topologicalClosure ⟨q, hq, rfl⟩) _
  obtain ⟨y, hy, he⟩ := closure_minimal Set.Subset.rfl hcl hx
  exact hd ((QuotientGroup.eq (s := D)).mp he.symm) (by simpa [mul_assoc] using hy)

end MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33Wanted
