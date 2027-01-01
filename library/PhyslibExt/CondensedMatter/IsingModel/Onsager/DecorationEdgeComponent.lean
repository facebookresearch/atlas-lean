/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationWalkSign
public import PhyslibExt.CondensedMatter.IsingModel.KWDualBijection

/-!

# Splitting a decorated even subgraph at a cycle

Removing the cycle through an external edge from a decorated even subgraph, and how torus edges,
homology and weights split.

## i. Overview

A decorated even subgraph containing the external edge at a dart `d` is the disjoint union of the
simple cycle through that edge and an even remainder. Under the decoration bijection the torus edge
set splits accordingly, the homology class is the sum of the two classes, and the product of edge
weights factors. When the cycle and the remainder have zero homology intersection, the edge-weighted
spin weight factors as well. This is the combinatorial step that matches removing a first-return
loop in Sherman's elimination.

## ii. Key results

- `ons_decorated_split_cycle_at_external` : split off the cycle through an external edge
- `ons_originalHomology_split` : homology classes add
- `ons_decoratedWeightedSpinWeight_split_of_isotropic` : spin weights factor for isotropic splits

## iii. Table of contents

- A. Splitting off a cycle
- B. Edges, homology and weights

## iv. References

- None; the material is standard.

-/

@[expose] public section

namespace StatMech.Onsager

open Finset SimpleGraph StatMech.Ising

/-! ## A. Splitting off a cycle -/

lemma ons_decorated_split_cycle_at_external
    (L : ℕ) [Fact (2 < L)]
    (D : ons_DecoratedEvenSubgraph L) (d : ons_Dart L)
    (hd : s(d, ons_dartRev L d) ∈ D.1) :
    ∃ (q : (ons_decGraph L).Walk d d)
      (R : ons_DecoratedEvenSubgraph L),
      q.IsCycle ∧ q.snd = ons_dartRev L d ∧
      D.1 = q.edges.toFinset ∪ R.1 ∧
      Disjoint q.edges.toFinset R.1 ∧
      (∀ v ∈ q.support, incCount R.1 v = 0) ∧
      incCount R.1 d = 0 ∧
      incCount R.1 (ons_dartRev L d) = 0 := by
  classical
  obtain ⟨ι, hiFintype, hiDecidable, base, p, hpcycle,
      hcover, hedgeDisj, hvertDisj⟩ :=
    ons_trivalent_even_cycle_decomposition (ons_decGraph L)
      (ons_decGraph_degree_le_three L) D.1 D.2
  let : Fintype ι := hiFintype
  let : DecidableEq ι := hiDecidable
  have hdi : ∃ i : ι, s(d, ons_dartRev L d) ∈
      (p i).edges.toFinset := by
    rw [hcover, Finset.mem_biUnion] at hd
    simpa using hd
  obtain ⟨i, hdi⟩ := hdi
  obtain ⟨q, hqcycle, hqsnd, hqedges⟩ :=
    ons_decCycle_root_at_external (p i) (hpcycle i) d hdi
  let C := (p i).edges.toFinset
  have hCD : C ⊆ D.1 := by
    intro edge hedge
    rw [hcover, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, hedge⟩
  have hCmem : C ∈ evenSubgraphs (ons_decGraph L) :=
    ons_cycle_edges_evenSubgraph (ons_decGraph L) (p i) (hpcycle i)
  have hdisj : Disjoint C (D.1 \ C) := Finset.disjoint_sdiff
  have hRmem : D.1 \ C ∈ evenSubgraphs (ons_decGraph L) := by
    have hD := D.2
    simp only [evenSubgraphs, Finset.mem_filter, Finset.mem_powerset] at hD hCmem ⊢
    exact ⟨Finset.sdiff_subset.trans hD.1,
      symmDiff_of_ge hCD ▸ isEvenSubgraph_symmDiff hD.2 hCmem.2⟩
  have hcount (F : Finset (Sym2 (ons_Dart L))) (hF : F ∈ evenSubgraphs (ons_decGraph L))
      (hdF : s(d, ons_dartRev L d) ∈ F) (v : ons_Dart L)
      (hvend : v ∈ s(d, ons_dartRev L d)) : incCount F v = 2 :=
    (incCount_eq_zero_or_two_of_trivalent (ons_decGraph L)
      (ons_decGraph_degree_le_three L) F hF v).resolve_left
      (Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨hdF, hvend⟩))
  have hcountR (v : ons_Dart L) (hvend : v ∈ s(d, ons_dartRev L d)) :
      incCount (D.1 \ C) v = 0 := by
    have hsum : incCount (C ∪ D.1 \ C) v = incCount C v + incCount (D.1 \ C) v := by
      rw [incCount, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      rfl
    rw [Finset.union_sdiff_of_subset hCD, hcount _ D.2 hd v hvend,
      hcount _ hCmem hdi v hvend] at hsum
    omega
  have hcountRSupport (v : ons_Dart L) (hvq : v ∈ q.support) :
      incCount (D.1 \ C) v = 0 := by
    have hvpi : v ∈ (p i).toSubgraph.verts := by
      rw [SimpleGraph.Walk.mem_verts_toSubgraph]
      rw [q.mem_support_iff_exists_mem_edges_of_not_nil hqcycle.not_nil] at hvq
      obtain ⟨edge, hedgeq, hvedge⟩ := hvq
      exact (p i).mem_support_of_mem_edges
        (List.mem_toFinset.mp (hqedges ▸ List.mem_toFinset.mpr hedgeq)) hvedge
    unfold incCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro edge hedgeR hvedge
    obtain ⟨hedgeD, hedgeC⟩ := Finset.mem_sdiff.mp hedgeR
    rw [hcover, Finset.mem_biUnion] at hedgeD
    obtain ⟨j, -, hedgej⟩ := hedgeD
    have hvpj : v ∈ (p j).toSubgraph.verts := by
      rw [SimpleGraph.Walk.mem_verts_toSubgraph]
      exact (p j).mem_support_of_mem_edges
        (List.mem_toFinset.mp hedgej) hvedge
    by_cases hij : i = j
    · subst j
      exact hedgeC hedgej
    · exact (Set.disjoint_left.mp
        (hvertDisj (Finset.mem_univ i) (Finset.mem_univ j) hij)) hvpi hvpj
  refine ⟨q, ⟨D.1 \ C, hRmem⟩, hqcycle, hqsnd, ?_, ?_, hcountRSupport,
    hcountR d (Sym2.mem_mk_left _ _), hcountR _ (Sym2.mem_mk_right _ _)⟩
  · rw [hqedges]
    exact (Finset.union_sdiff_of_subset hCD).symm
  · rw [hqedges]
    exact hdisj

lemma ons_cycle_vertices_disjoint_of_incCount_zero
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {u v : V} (q : G.Walk u u) (p : G.Walk v v)
    (hp : p.IsCycle) (F : Finset (Sym2 V))
    (hzero : ∀ w ∈ q.support, incCount F w = 0)
    (hpF : p.edges.toFinset ⊆ F) :
    Disjoint q.toSubgraph.verts p.toSubgraph.verts := by
  rw [Set.disjoint_left]
  intro w hwq hwp
  have hwq' : w ∈ q.support := q.mem_verts_toSubgraph.mp hwq
  have hwp' : w ∈ p.support := p.mem_verts_toSubgraph.mp hwp
  rw [p.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil] at hwp'
  obtain ⟨edge, hedgep, hwedge⟩ := hwp'
  have hedgeF : edge ∈ F := hpF (List.mem_toFinset.mpr hedgep)
  have hpos : 0 < incCount F w := by
    unfold incCount
    apply Finset.card_pos.mpr
    exact ⟨edge, Finset.mem_filter.mpr ⟨hedgeF, hwedge⟩⟩
  rw [hzero w hwq'] at hpos
  omega

/-! ## B. Edges, homology and weights -/

lemma ons_originalEdgesOfDecorated_split
    (L : ℕ) [Fact (2 < L)]
    (D R : ons_DecoratedEvenSubgraph L) {d : ons_Dart L}
    (q : (ons_decGraph L).Walk d d)
    (hsplit : D.1 = q.edges.toFinset ∪ R.1) :
    ons_originalEdgesOfDecorated L D =
      ons_walkOriginalEdges q ∪ ons_originalEdgesOfDecorated L R := by
  classical
  rw [← ons_decoratedExternalEdges_image L D,
    ← ons_decoratedExternalEdges_image L R]
  unfold ons_walkOriginalEdges ons_walkExternalEdges
  have hext : ons_decoratedExternalEdges D.1 =
      ons_decoratedExternalEdges q.edges.toFinset ∪
        ons_decoratedExternalEdges R.1 := by
    ext edge
    simp only [ons_decoratedExternalEdges, Finset.mem_filter,
      Finset.mem_union]
    rw [hsplit, Finset.mem_union]
    tauto
  rw [hext, Finset.image_union]

lemma ons_originalEdgesOfDecorated_split_disjoint
    (L : ℕ) [Fact (2 < L)]
    (R : ons_DecoratedEvenSubgraph L) {d : ons_Dart L}
    (q : (ons_decGraph L).Walk d d)
    (hdisj : Disjoint q.edges.toFinset R.1) :
    Disjoint (ons_walkOriginalEdges q)
      (ons_originalEdgesOfDecorated L R) := by
  classical
  rw [← ons_decoratedExternalEdges_image L R]
  unfold ons_walkOriginalEdges ons_walkExternalEdges
  rw [Finset.disjoint_left]
  intro edge heq heR
  rcases Finset.mem_image.mp heq with ⟨eq, heqExt, heqProj⟩
  rcases Finset.mem_image.mp heR with ⟨eR, heRExt, heRProj⟩
  have heqData := Finset.mem_filter.mp heqExt
  have heRData := Finset.mem_filter.mp heRExt
  have hproj : ons_decEdgeProjection eR = ons_decEdgeProjection eq :=
    heRProj.trans heqProj.symm
  have hedge : eq = eR :=
    ons_decEdgeProjection_injective_of_external L
      heqData.2 heRData.2 hproj.symm
  subst eR
  exact (Finset.disjoint_left.mp hdisj) heqData.1 heRData.1

lemma ons_originalHomology_split
    (L : ℕ) [Fact (2 < L)]
    (D R : ons_DecoratedEvenSubgraph L) {d : ons_Dart L}
    (q : (ons_decGraph L).Walk d d)
    (hsplit : D.1 = q.edges.toFinset ∪ R.1)
    (hdisj : Disjoint q.edges.toFinset R.1) :
    ons_evenHomology L (ons_originalEdgesOfDecorated L D) =
      ons_evenHomology L (ons_walkOriginalEdges q) +
        ons_evenHomology L (ons_originalEdgesOfDecorated L R) := by
  rw [ons_originalEdgesOfDecorated_split L D R q hsplit]
  exact ons_evenHomology_union L _ _
    (ons_originalEdgesOfDecorated_split_disjoint L R q hdisj)

lemma ons_originalWeight_split
    (L : ℕ) [Fact (2 < L)]
    (D R : ons_DecoratedEvenSubgraph L) {d : ons_Dart L}
    (q : (ons_decGraph L).Walk d d)
    (hsplit : D.1 = q.edges.toFinset ∪ R.1)
    (hdisj : Disjoint q.edges.toFinset R.1)
    (weight : Sym2 (ZMod L × ZMod L) → ℂ) :
    (∏ edge ∈ ons_originalEdgesOfDecorated L D, weight edge) =
      (∏ edge ∈ ons_walkOriginalEdges q, weight edge) *
        ∏ edge ∈ ons_originalEdgesOfDecorated L R, weight edge := by
  rw [ons_originalEdgesOfDecorated_split L D R q hsplit]
  exact Finset.prod_union
    (ons_originalEdgesOfDecorated_split_disjoint L R q hdisj)

lemma ons_decoratedWeightedSpinWeight_split_of_isotropic
    (L : ℕ) [Fact (2 < L)]
    (D R : ons_DecoratedEvenSubgraph L) {d : ons_Dart L}
    (q : (ons_decGraph L).Walk d d)
    (hsplit : D.1 = q.edges.toFinset ∪ R.1)
    (hdisj : Disjoint q.edges.toFinset R.1)
    (weight : Sym2 (ZMod L × ZMod L) → ℂ) (a b : Fin 2)
    (hisotropic : ons_homologyIntersection
      (ons_evenHomology L (ons_walkOriginalEdges q))
      (ons_evenHomology L (ons_originalEdgesOfDecorated L R)) = 0) :
    ons_decoratedWeightedSpinWeight L weight a b D =
      ((ons_spinCharacter a b
          (ons_evenHomology L (ons_walkOriginalEdges q)) : ℂ) *
        ∏ edge ∈ ons_walkOriginalEdges q, weight edge) *
      ons_decoratedWeightedSpinWeight L weight a b R := by
  have hcharReal := ons_spinCharacter_add_of_intersection_zero a b
    (ons_evenHomology L (ons_walkOriginalEdges q))
    (ons_evenHomology L (ons_originalEdgesOfDecorated L R)) hisotropic
  have hchar :
      (ons_spinCharacter a b
        (ons_evenHomology L (ons_walkOriginalEdges q) +
          ons_evenHomology L (ons_originalEdgesOfDecorated L R)) : ℂ) =
        (ons_spinCharacter a b
          (ons_evenHomology L (ons_walkOriginalEdges q)) : ℂ) *
        (ons_spinCharacter a b
          (ons_evenHomology L (ons_originalEdgesOfDecorated L R)) : ℂ) := by
    exact_mod_cast hcharReal
  rw [ons_decoratedWeightedSpinWeight,
    ons_originalHomology_split L D R q hsplit hdisj, hchar,
    ons_originalWeight_split L D R q hsplit hdisj,
    ons_decoratedWeightedSpinWeight]
  ring

end StatMech.Onsager
