/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The space of closed subgroups is a k-space (Kourovka Notebook Problem 9.46)

Kourovka Notebook, Archive of Solved Problems, Problem 9.46 (I. V. Protasov): let `G` be a locally
compact group of countable weight and `L(G)` the space of all its closed subgroups equipped with the
`E`-topology. Then is `L(G)` a `k`-space?
-/

module

public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import MathlibExt.Topology.ClosedSubgroupSpace.ShrinkingTube
public import MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63

open Filter Set TopologicalSpace Topology
open MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63Wanted
  (vietorisTopology)

attribute [local instance] vietorisTopology

namespace ClosedSubgroupSpace

variable {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

local notation "ClosedSubs" => {H : Subgroup G // IsClosed (H : Set G)}

/-- Approximate `H` from below while retaining finitely many hits. Use closed sets for the
sequentially closed family and their interiors for the neighborhood of `H`. -/
private lemma exists_subgroup_meeting {A : Set ClosedSubs} (hA : IsSeqClosed A)
    {H : ClosedSubs} (hH : H ∈ closure A) {D : ℕ → Set G} (hD : ∀ i, IsClosed (D i))
    (hHD : ∀ i, ((H.1 : Set G) ∩ interior (D i)).Nonempty) (s : Finset ℕ) :
    ∃ K ∈ A, K.1 ≤ H.1 ∧ ∀ i ∈ s, ((K.1 : Set G) ∩ D i).Nonempty := by
  let B := {K : ClosedSubs | K ∈ A ∧ ∀ i ∈ s, ((K.1 : Set G) ∩ D i).Nonempty}
  have hB : IsSeqClosed B := by
    intro K L hK ht
    refine ⟨hA (fun n ↦ (hK n).1) ht, fun i hi ↦ ?_⟩
    by_contra h
    have ho : IsOpen {S : ClosedSubs | (S.1 : Set G) ⊆ (D i)ᶜ} :=
      isOpen_generateFrom_of_mem (.inl ⟨_, (hD i).isOpen_compl, rfl⟩)
    obtain ⟨n, hn⟩ := (ht.eventually (ho.mem_nhds (fun x hx hxD ↦ h ⟨x, hx, hxD⟩))).exists
    obtain ⟨x, hx, hxD⟩ := (hK n).2 i hi
    exact hn hx hxD
  by_contra h
  obtain ⟨O, ho, hHO, havoid⟩ := exists_open_superset_avoiding (H := H) hB
    (fun K hK hle ↦ h ⟨K, hK.1, hle, hK.2⟩)
  have hup : IsOpen {K : ClosedSubs | (K.1 : Set G) ⊆ O} :=
    isOpen_generateFrom_of_mem (.inl ⟨O, ho, rfl⟩)
  have hlow : IsOpen (⋂ i ∈ s, {K : ClosedSubs | ((K.1 : Set G) ∩ interior (D i)).Nonempty}) :=
    isOpen_biInter_finset fun i _ ↦ isOpen_generateFrom_of_mem (.inr ⟨_, isOpen_interior, rfl⟩)
  obtain ⟨K, ⟨hKO, hKD⟩, hKA⟩ := mem_closure_iff.mp hH _ (hup.inter hlow)
    ⟨hHO, mem_iInter₂.mpr fun i _ ↦ hHD i⟩
  apply havoid K ⟨hKA, ?_⟩ hKO
  intro i hi
  obtain ⟨x, hx, hxD⟩ := mem_iInter₂.mp hKD i hi
  exact ⟨x, hx, interior_subset hxD⟩

private theorem sequentialSpace : SequentialSpace ClosedSubs := by
  constructor
  intro A hA
  apply isClosed_of_closure_subset
  intro H hH
  let b := {U ∈ countableBasis G | ((H.1 : Set G) ∩ U).Nonempty}
  have hb : b.Countable := (countable_countableBasis G).mono fun _ h ↦ h.1
  have hne : b.Nonempty := by
    obtain ⟨U, hU, h1, -⟩ := (isBasis_countableBasis G).exists_subset_of_mem_open
      (mem_univ (1 : G)) isOpen_univ
    exact ⟨U, hU, 1, H.1.one_mem, h1⟩
  obtain ⟨U, hU⟩ := hb.exists_eq_range hne
  have shrink (i : ℕ) : ∃ D : Set G, IsClosed D ∧ ((H.1 : Set G) ∩ interior D).Nonempty ∧
      D ⊆ U i := by
    have hi : U i ∈ b := hU.symm ▸ mem_range_self i
    obtain ⟨x, hx, hxi⟩ := hi.2
    obtain ⟨D, hD, hxD, hsub⟩ := exists_compact_subset ((isBasis_countableBasis G).isOpen hi.1) hxi
    exact ⟨D, hD.isClosed, ⟨x, hx, hxD⟩, hsub⟩
  choose D hD hHD hDU using shrink
  choose K hKA hKH hKD using fun n ↦ exists_subgroup_meeting hA hH hD hHD (Finset.range n)
  apply hA hKA
  apply tendsto_nhds_generateFrom_iff.mpr
  rintro _ (⟨O, -, rfl⟩ | ⟨O, ho, rfl⟩) h
  · exact Eventually.of_forall fun n ↦ (show ((K n).1 : Set G) ⊆ H.1 from hKH n).trans h
  · obtain ⟨x, hx, hxO⟩ := h
    obtain ⟨V, hV, hxV, hVO⟩ := (isBasis_countableBasis G).exists_subset_of_mem_open hxO ho
    obtain ⟨i, rfl⟩ := (show V ∈ range U from hU ▸ (show V ∈ b from ⟨hV, x, hx, hxV⟩))
    filter_upwards [eventually_gt_atTop i] with n hn
    obtain ⟨y, hy, hyD⟩ := hKD n i (Finset.mem_range.mpr hn)
    exact ⟨y, hy, hVO (hDU i hyD)⟩

end ClosedSubgroupSpace

@[expose] public section

namespace MathlibExt.Topology.ClosedSubgroupSpaceKSpaceKourovka9Problem46Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 9.46 (I. V.
Protasov). UnsolvedMath record UM-00700579 (`KOU-9.46`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Reading. `G` is a Hausdorff locally compact group; countable weight is second countability. The
`E`-topology is the Vietoris topology on the closed subgroups (the 8.63 module's `vietorisTopology`;
Protasov's survey arXiv:1809.00139, §2). A `k`-space is a space whose topology is determined by its
compact subsets; Mathlib's `CompactlyGeneratedSpace` (topology coinduced by the maps from compact
Hausdorff spaces) is that notion for Hausdorff spaces, and the Vietoris space of closed subsets of a
regular space such as `G` is Hausdorff.
-/

/-- Kourovka 9.46 (I. V. Protasov): for a locally compact group `G` of countable weight, the space
of closed subgroups of `G` with the `E`-topology (Vietoris topology) is a `k`-space. -/
def closedSubgroupSpaceIsKSpace : Prop :=
  ∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G], @CompactlyGeneratedSpace _ (vietorisTopology G)

/--
Resolved true: for a locally compact group of countable weight the space of closed subgroups with
the Vietoris topology is a `k`-space (Protasov 1986, as the Kourovka Archive records; restated in
Protasov's survey, §2.1, as a corollary of Theorem 2.3). Source: E. I. Khukhro and V. D. Mazurov
(eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49
(2026), Archive of Solved Problems, Problem 9.46 (I. V. Protasov); resolution: I. V. Protasov, Dokl.
Akad. Nauk Ukr. SSR Ser. A 10 (1986), 64-66 (Russian); restated in I. V. Protasov, Selective survey
on spaces of closed subgroups of topological groups, arXiv:1809.00139 (2018), Kourovka Archive,
Problem 9.46: Yes (Protasov); survey, §2.1, corollary of Theorem 2.3: S(G) is a k-space for each
locally compact group G of countable weight, https://arxiv.org/abs/1809.00139.
-/
public theorem closedSubgroupSpaceIsKSpace_holds : closedSubgroupSpaceIsKSpace := by
  intro G _ _ _ _ _ _
  have := ClosedSubgroupSpace.sequentialSpace (G := G)
  infer_instance

end MathlibExt.Topology.ClosedSubgroupSpaceKSpaceKourovka9Problem46Wanted
