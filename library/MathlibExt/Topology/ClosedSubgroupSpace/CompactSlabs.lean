/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Sequences
public import MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Sets.VietorisTopology

/-!
# Closed subgroups in a compact set

On a fixed compact subset of the ambient group, Mathlib's Vietoris topology on `Compacts`
provides subsequential limits. Closure under `(x, y) ↦ x * y⁻¹` passes to these limits by
continuity of products and images of compact sets.
-/

open Filter Set TopologicalSpace Topology
open MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63Wanted
  (vietorisTopology)

namespace ClosedSubgroupSpace

attribute [local instance] vietorisTopology

variable {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [T2Space G]

private lemma subgroup_of_limit {K : ℕ → Compacts G} {L : Compacts G}
    (hK : ∀ n, ∃ H : Subgroup G, (K n : Set G) = H) (h : Tendsto K atTop (𝓝 L)) :
    ∃ H : Subgroup G, (L : Set G) = H := by
  have h1 : {(1 : G)} ⊆ (L : Set G) := by
    apply (Compacts.isClosed_supersets {(1 : G)}).mem_of_tendsto h
    refine Eventually.of_forall fun n ↦ ?_
    obtain ⟨H, hH⟩ := hK n
    exact singleton_subset_iff.mpr (hH.symm ▸ H.one_mem)
  let f : G × G → G := fun p ↦ p.1 * p.2⁻¹
  have hf : Continuous f := continuous_fst.mul continuous_snd.inv
  have hdiv : Continuous (fun S : Compacts G ↦ (S ×ˢ S).map f hf) :=
    hf.compacts_map.comp (Compacts.continuous_prod.comp (continuous_id.prodMk continuous_id))
  have hle : (L ×ˢ L).map f hf ≤ L := by
    apply le_of_tendsto_of_tendsto ((hdiv.tendsto L).comp h) h
    refine Eventually.of_forall fun n ↦ ?_
    change f '' ((K n : Set G) ×ˢ (K n : Set G)) ⊆ (K n : Set G)
    obtain ⟨H, hH⟩ := hK n
    rw [hH]
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact H.mul_mem hx (H.inv_mem hy)
  exact ⟨Subgroup.ofDiv L ⟨1, h1 rfl⟩ (fun x hx y hy ↦ hle ⟨(x, y), ⟨hx, hy⟩, rfl⟩), rfl⟩

/-- In a second-countable Hausdorff topological group, the closed subgroups contained in a
fixed compact set form a sequentially compact family for the Vietoris topology. -/
public theorem isSeqCompact_subgroups_subset [SecondCountableTopology G] {C : Set G}
    (hC : IsCompact C) :
    IsSeqCompact {H : {H : Subgroup G // IsClosed (H : Set G)} | (H.1 : Set G) ⊆ C} := by
  intro H hH
  let K : ℕ → Compacts G := fun n ↦
    ⟨(H n).1, hC.of_isClosed_subset (H n).2 (hH n)⟩
  obtain ⟨L, hL, φ, hφ, ht⟩ := (Compacts.isCompact_subsets_of_isCompact hC).tendsto_subseq
    (x := K) hH
  obtain ⟨S, hS⟩ := subgroup_of_limit (fun n ↦ ⟨(H (φ n)).1, rfl⟩) ht
  have hSC : (S : Set G) ⊆ C := hS ▸ (show (L : Set G) ⊆ C from hL)
  refine ⟨⟨S, hS ▸ L.isCompact.isClosed⟩, hSC, φ, hφ, ?_⟩
  apply tendsto_nhds_generateFrom_iff.mpr
  rintro _ (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩) h
  · exact ht (IsOpen.mem_nhds (Compacts.isOpen_subsets_of_isOpen hU) (by
      change (L : Set G) ⊆ U
      rw [hS]
      exact h))
  · exact ht (IsOpen.mem_nhds (Compacts.isOpen_inter_nonempty_of_isOpen hU) (by
      change ((L : Set G) ∩ U).Nonempty
      rw [hS]
      exact h))

end ClosedSubgroupSpace
