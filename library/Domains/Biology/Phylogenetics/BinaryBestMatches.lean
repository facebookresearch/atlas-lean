/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.AhoTreeCharacterization
import Domains.Biology.ComputationalBiology.SymmetricBestHits

/-!
# Extended informative triples of best match graphs

For a fixed binary tree, explanation is equivalent to sink-free colouring and display of
all extended informative triples. Display suffices even for a multifurcating tree when the
colouring is sink-free.

This criterion also characterizes existence of a binary explanation by consistency of
the extended informative triples together with sink-free colouring.

Source: ATLAS, *Binary-explainable BMGs are characterized by consistency of the extended
informative triples* (definitions, Theorem and Expansion). The fixed-tree criterion is
derived here.
-/

namespace Domains.Biology.Phylogenetics.BinaryBestMatches

open Cslib.Bioinformatics.Phylogenetics.Splits
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)
open WantedExt.Biology.AhoTreeCharacterizationWanted
open Domains.Biology.ComputationalBiology.SymmetricBestHits (IsBestMatch)

variable {α S : Type*} {G : Digraph α} {σ : α → S}

/-- A sink-free colouring is proper, and each vertex has an outgoing arc to some vertex of
any other colour present in the graph. Unused colours impose no requirement. -/
public abbrev IsSinkFreeColored (G : Digraph α) (σ : α → S) : Prop :=
  (∀ x y, G.Adj x y → σ x ≠ σ y) ∧
    ∀ x b, σ x ≠ σ b → ∃ y, σ y = σ b ∧ G.Adj x y

/-- The forbidden triples `xy|z` have two distinct targets of the same colour, different
from that of `x`, with arcs from `x` to both. -/
public abbrev forbiddenTriples (G : Digraph α) (σ : α → S) : Set (Triplet α) :=
  {t | t.y ≠ t.z ∧ σ t.x ≠ σ t.y ∧ σ t.y = σ t.z ∧ G.Adj t.x t.y ∧ G.Adj t.x t.z}

/-- Extend the informative triples by `yz|x` for each forbidden `xy|z`. Both orders of
the two tied targets occur. -/
public abbrev extendedInformativeTriples (G : Digraph α) (σ : α → S) : Set (Triplet α) :=
  informativeTriples G σ ∪ {t | (⟨t.z, t.x, t.y⟩ : Triplet α) ∈ forbiddenTriples G σ}

variable [Fintype α] [DecidableEq α] {H : Finset (Finset α)} {x y z : α}

omit [DecidableEq α] in
private theorem display_incompatible (hH : IsHierarchy Finset.univ H)
    (h : DisplaysTriplet H ⟨x, y, z⟩) : ¬ DisplaysTriplet H ⟨x, z, y⟩ := by
  obtain ⟨A, hA, hx, hy, hz⟩ := h
  rintro ⟨B, hB, hx', hz', hy'⟩
  rcases hH.2.2.2 A hA B hB with h | h | h
  · exact hy' (h hy)
  · exact hz (h hz')
  · exact Finset.disjoint_left.mp h hx hx'

private theorem display_of_binary_tie (hH : IsBinaryHierarchy Finset.univ H)
    (hxy : x ≠ y) (hyz : ¬ DisplaysTriplet H ⟨x, y, z⟩)
    (hzy : ¬ DisplaysTriplet H ⟨x, z, y⟩) : DisplaysTriplet H ⟨y, z, x⟩ := by
  -- In a smallest cluster containing x and y, the child containing x contains neither target.
  have hne : (H.filter fun C => x ∈ C ∧ y ∈ C).Nonempty :=
    ⟨_, Finset.mem_filter.mpr ⟨hH.1, Finset.mem_univ x, Finset.mem_univ y⟩⟩
  obtain ⟨C, hc, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  obtain ⟨hC, hx, hy⟩ := Finset.mem_filter.mp hc
  have hz : z ∈ C := Classical.byContradiction fun hn => hyz ⟨C, hC, hx, hy, hn⟩
  obtain ⟨A, hA, B, hB, hd, hu⟩ := hH.2.2.2.2 C hC (Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩)
  have split {D E : Finset α} (hD : D ∈ H) (hE : E ∈ H) (hde : Disjoint D E)
      (he : D ∪ E = C) (hxd : x ∈ D) : DisplaysTriplet H ⟨y, z, x⟩ := by
    have hny : y ∉ D := by
      intro hyd
      obtain ⟨w, hw⟩ := (hH.2.1 E hE).1
      have hlt : D ⊂ C := by
        rw [← he]
        exact ⟨Finset.subset_union_left, fun h =>
          Finset.disjoint_left.mp hde (h (Finset.mem_union_right D hw)) hw⟩
      exact (Finset.card_lt_card hlt).not_ge (hmin D (Finset.mem_filter.mpr ⟨hD, hxd, hyd⟩))
    have hnz : z ∉ D := fun hzd => hzy ⟨D, hD, hxd, hzd, hny⟩
    rw [← he] at hy hz
    exact ⟨E, hE, (Finset.mem_union.mp hy).resolve_left hny,
      (Finset.mem_union.mp hz).resolve_left hnz, Finset.disjoint_left.mp hde hxd⟩
  rw [← hu] at hx
  exact (Finset.mem_union.mp hx).elim (split hA hB hd hu)
    (split hB hA hd.symm ((Finset.union_comm _ _).trans hu))

/-- A binary explanation is a fully resolved hierarchy on all vertices whose directed
best matches, including ties, give exactly the arcs of the graph. -/
public def IsBinaryExplainable (G : Digraph α) (σ : α → S) : Prop :=
  ∃ H : Finset (Finset α), IsBinaryHierarchy Finset.univ H ∧ Explains H G σ

private theorem no_triplet_iff_lca_subset :
    ¬ DisplaysTriplet H ⟨x, z, y⟩ ↔ lcaCluster H x y ⊆ lcaCluster H x z := by
  classical
  constructor
  · intro h w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun C hC hx hz => ?_⟩
    apply (Finset.mem_filter.mp hw).2 C hC hx
    exact Classical.byContradiction fun hn => h ⟨C, hC, hx, hz, hn⟩
  · rintro h ⟨C, hC, hx, hz, hy⟩
    have hmem : y ∈ lcaCluster H x y :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ hb => hb⟩
    exact hy ((Finset.mem_filter.mp (h hmem)).2 C hC hx hz)

-- For a fixed query the candidate LCA clusters are nested, so smaller size means a better hit.
private theorem lcaScore_le_iff (hH : IsHierarchy Finset.univ H) :
    (lcaCluster H x y).card ≤ (lcaCluster H x z).card ↔ ¬ DisplaysTriplet H ⟨x, z, y⟩ := by
  refine ⟨fun h ht => ?_, fun h => Finset.card_le_card (no_triplet_iff_lca_subset.mp h)⟩
  have hsub := no_triplet_iff_lca_subset.mp (display_incompatible hH ht)
  exact no_triplet_iff_lca_subset.mpr (Finset.eq_of_subset_of_card_le hsub h).ge ht

private theorem bestMatchGraph_adj_iff (hH : IsHierarchy Finset.univ H) :
    (bestMatchGraph H σ).Adj x y ↔
      IsBestMatch σ (fun u v => OrderDual.toDual (lcaCluster H u v).card) x y := by
  change (σ x ≠ σ y ∧ ∀ z, σ z = σ y → lcaCluster H x y ⊆ lcaCluster H x z) ↔
    (σ y ≠ σ x ∧ ∀ z, σ z = σ y → (lcaCluster H x y).card ≤ (lcaCluster H x z).card)
  simp only [ne_comm (a := σ y), lcaScore_le_iff hH, no_triplet_iff_lca_subset]

/-- If the colouring is sink-free, every hierarchy displaying all the extended informative
triples explains the graph. The hierarchy need not be binary.

Source: ATLAS, *Binary-explainable BMGs are characterized by consistency of the extended
informative triples* (Expansion). -/
public theorem explains_of_extendedInformativeTriples (hH : IsHierarchy Finset.univ H)
    (hs : IsSinkFreeColored G σ) (ht : ∀ t ∈ extendedInformativeTriples G σ, DisplaysTriplet H t) :
    Explains H G σ := by
  have info {a b c : α} (hab : G.Adj a b) (hac : ¬ G.Adj a c) (hbc : σ b = σ c) :
      DisplaysTriplet H ⟨a, b, c⟩ := by
    have h := hs.1 a b hab
    exact ht _ (.inl ⟨fun e => h (congrArg σ e), fun e => h ((congrArg σ e).trans hbc.symm),
      fun (e : b = c) => hac (e ▸ hab), h, hbc, hab, hac⟩)
  refine ⟨hH, Digraph.ext ?_⟩
  funext a b
  apply propext
  constructor
  · intro h
    by_contra hn
    obtain ⟨c, hc, hac⟩ := hs.2 a b h.1
    exact no_triplet_iff_lca_subset.mpr (h.2 c hc) (info hac hn hc)
  · intro hab
    refine ⟨hs.1 a b hab, fun c hc => no_triplet_iff_lca_subset.mp ?_⟩
    by_cases hac : G.Adj a c
    · by_cases hcb : c = b
      · subst c
        exact no_triplet_iff_lca_subset.mpr (Finset.Subset.refl _)
      · rintro ⟨C, hC, ha, hc', hb⟩
        have htie : DisplaysTriplet H ⟨c, b, a⟩ :=
          ht _ (.inr ⟨hcb, hs.1 a c hac, hc, hac, hab⟩)
        exact display_incompatible hH htie ⟨C, hC, hc', ha, hb⟩
    · exact display_incompatible hH (info hab hac hc.symm)

/-- A given binary hierarchy explains a digraph exactly when its colouring is sink-free
and the hierarchy displays each extended informative triple. Colours range over the image
of the colouring, with no restriction on the number of occurrences of each colour.

Source: ATLAS, *Binary-explainable BMGs are characterized by consistency of the extended
informative triples* (Theorem and Expansion). The fixed-tree equivalence is derived here. -/
public theorem binary_explains_iff_extendedTriples (hH : IsBinaryHierarchy Finset.univ H) :
    Explains H G σ ↔ IsSinkFreeColored G σ ∧
      ∀ t ∈ extendedInformativeTriples G σ, DisplaysTriplet H t := by
  classical
  refine ⟨fun h => ?_, fun h => explains_of_extendedInformativeTriples
    (IsBinaryHierarchy.isHierarchy hH) h.1 h.2⟩
  rw [← h.2]
  refine ⟨⟨fun _ _ ha => ha.1, ?_⟩, ?_⟩
  · intro a b hab
    have hne : (Finset.univ.filter fun c => σ c = σ b).Nonempty :=
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image _ (fun d => (lcaCluster H a d).card) hne
    have hcb := (Finset.mem_filter.mp hc).2
    refine ⟨c, hcb, (bestMatchGraph_adj_iff h.1).mpr ⟨fun e => hab (e.symm.trans hcb), ?_⟩⟩
    exact fun d hd => hmin d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.trans hcb⟩)
  · rintro ⟨a, b, c⟩ (⟨_, _, _, hab, hbc, hhit, hmiss⟩ | ⟨_, hca, hab, h₁, h₂⟩)
    · by_contra hn
      refine hmiss ⟨fun e => hab (e.trans hbc.symm), fun d hd => ?_⟩
      exact (no_triplet_iff_lca_subset.mp hn).trans (hhit.2 d (hd.trans hbc.symm))
    · exact display_of_binary_tie hH (fun e => hca (congrArg σ e))
        (no_triplet_iff_lca_subset.mpr (h₂.2 a hab))
        (no_triplet_iff_lca_subset.mpr (h₁.2 b hab.symm))

/-- Every hierarchy displaying the extended informative triples of a sink-free coloured
digraph admits a binary refinement that explains the digraph.

Source: ATLAS, *Binary-explainable BMGs are characterized by consistency of the extended
informative triples* (Theorem and Expansion). The refinement from any displaying tree is
derived here. -/
public theorem exists_binary_explaining_refinement (hH : IsHierarchy Finset.univ H)
    (hs : IsSinkFreeColored G σ) (ht : ∀ t ∈ extendedInformativeTriples G σ, DisplaysTriplet H t) :
    ∃ K, H ⊆ K ∧ IsBinaryHierarchy Finset.univ K ∧ Explains K G σ := by
  obtain ⟨K, hK, hsub⟩ := exists_isBinaryHierarchy_superset (hH.2.1 _ hH.1).1 hH.2.1 hH.2.2.2
  refine ⟨K, hsub, hK, (binary_explains_iff_extendedTriples hK).mpr ⟨hs, ?_⟩⟩
  intro t h
  obtain ⟨C, hC, hdisplay⟩ := ht t h
  exact ⟨C, hsub hC, hdisplay⟩

/-- A finite coloured digraph has a binary explanation if and only if its colouring is
sink-free (including properness) and one hierarchy on its full vertex set displays all
extended informative triples. This allows a single colour or a single vertex; on no
vertices neither side holds.

Source: ATLAS, *Binary-explainable BMGs are characterized by consistency of the extended
informative triples* (Theorem, equivalence). The formulation including improper colourings
and the empty case is derived here. -/
public theorem isBinaryExplainable_iff_extendedTriples :
    IsBinaryExplainable G σ ↔ IsSinkFreeColored G σ ∧
      ∃ H, IsHierarchy Finset.univ H ∧
        ∀ t ∈ extendedInformativeTriples G σ, DisplaysTriplet H t := by
  constructor
  · rintro ⟨H, hH, he⟩
    obtain ⟨hs, ht⟩ := (binary_explains_iff_extendedTriples hH).mp he
    exact ⟨hs, H, he.1, ht⟩
  · rintro ⟨hs, H, hH, ht⟩
    obtain ⟨K, _, hK, he⟩ := exists_binary_explaining_refinement hH hs ht
    exact ⟨K, hK, he⟩

end Domains.Biology.Phylogenetics.BinaryBestMatches
