/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsLCA
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Hierarchical orthologous groups as components of the orthology graph

For a forest of reconciled gene trees and a taxonomic range $R$, a clade of the species tree, the
hierarchical orthologous groups (HOGs) for $R$ are the leaf sets of the topmost speciation nodes all
of whose leaves are genes of species in $R$. This module proves that the HOGs are pairwise disjoint,
that genes in distinct HOGs are not orthologous, that the HOGs are the vertex sets of the connected
components of the orthology graph induced by the genes of species in $R$ with singletons removed,
and that each of these components has diameter at most $2$.

## Main definitions

* `IsGeneForest`, `IsReconciled`: a forest of gene trees, by its clusters, whose speciation nodes
  are binary and separate two disjoint clades of the species tree.
* `groupRoots`: the topmost in-range speciation nodes $N_R$, whose leaf sets are the HOGs for $R$;
  `subtree`: the subtree rooted at a node.
* `orthologyGraph`, `orthologyVertices`, `rangeOrthologyGraph`: the orthology graph and its
  subgraph $O_R$ induced by the genes of species in $R$ with singletons removed.

## Main results

* `hierarchicalOrthologousGroups`: the Proposition, Lemmas 1 and 2, and the fact that a gene in
  no HOG for $R$ is not a vertex of $O_R$.

## Conventions

The genes form a finite type `G` and the species a finite type `Sp`; `σ g` is the species of the
gene `g`. A rooted gene tree with no unary node, and so a forest of such trees with distinct
present-day genes as leaves, is encoded by its clusters: the leaf sets of its nodes, which are
nonempty and pairwise nested or disjoint, with a singleton for every gene. A node is identified
with its cluster, so the HOG of a node of $N_R$ is the node itself, and the bijection between $N_R$
and the HOGs is the identity. The roots of the trees are the maximal clusters, and each gene lies
in exactly one tree. The speciation nodes are a set `spec` of clusters; the other inner clusters
are the duplication nodes. The species tree is a hierarchy `S` of clades on all species
(`Cslib.Bioinformatics.Phylogenetics.Splits.IsHierarchy`), and the last common ancestral gene of
two genes is `Domains.Biology.Phylogenetics.RobinsonFouldsLCA.lcaCluster Finset.univ F {g, h}`,
the intersection of the clusters that contain both. Main's map-based reconciliations of single
binary gene trees (`RootedBinTree` and `IsReconciliation`, in the modules of
`Domains.Biology.ComputationalBiology`) do not fit here: the source works with a forest whose
speciation and duplication labels are data.

## References

* [A. M. Altenhoff, M. Gil, G. H. Gonnet and C. Dessimoz, *Inferring Hierarchical Orthologous
  Groups from Orthologous Gene Pairs*, PLoS ONE 8 (2013), e53786][altenhoff2013inferring]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.HierarchicalOrthologousGroups

open Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.Phylogenetics.RobinsonFouldsLCA (lcaCluster)

variable {G Sp : Type*} [Fintype G] [DecidableEq G] [DecidableEq Sp]

/-- **Forest of gene trees.** A forest of rooted gene trees with no unary node whose leaves are the
genes, each gene in exactly one tree, is encoded here by its clusters: a family $F$ of sets of genes
is such a family of clusters if its members are nonempty, every gene forms a singleton member, and
any two members are nested or disjoint. The members are the leaf sets of the nodes, and the maximal
members are those of the roots.

Source: [A. M. Altenhoff, M. Gil, G. H. Gonnet and C. Dessimoz, *Inferring Hierarchical Orthologous
Groups from Orthologous Gene Pairs* (PLoS ONE 8, 2013, e53786, Methods, Labelled Gene Trees,
Species Trees, and Hierarchical Orthologous Groups, pp. 2-3)][altenhoff2013inferring]. -/
def IsGeneForest (F : Finset (Finset G)) : Prop :=
  (∀ C ∈ F, C.Nonempty) ∧ (∀ g, {g} ∈ F) ∧ ∀ C ∈ F, ∀ D ∈ F, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D

/-- **Reconciled speciation nodes.** Let $F$ be the clusters of a forest of gene trees, a subset of
$F$ the speciation nodes, $S$ a hierarchy of clades of species and $\sigma$ the map sending each
gene to its species. The speciation nodes are reconciled with the species tree if every speciation
node $C$ is the union of two disjoint clusters $C_1, C_2 \in F$, its two children, and there are
disjoint clades $A, B \in S$ with $\sigma(g) \in A$ for every $g \in C_1$ and $\sigma(g) \in B$
for every $g \in C_2$: the two children descend into the two sides of a split of the species tree.
This formalizes the correspondence between the speciation nodes of the gene trees and the
speciation events of the species tree.

Source: [A. M. Altenhoff, M. Gil, G. H. Gonnet and C. Dessimoz, *Inferring Hierarchical Orthologous
Groups from Orthologous Gene Pairs* (PLoS ONE 8, 2013, e53786, Methods, Labelled Gene Trees,
Species Trees, and Hierarchical Orthologous Groups, pp. 2-3, and the proofs of Lemmas 1 and 2, on
the left and right subtrees of a speciation node)][altenhoff2013inferring]. -/
def IsReconciled (F spec : Finset (Finset G)) (S : Finset (Finset Sp)) (σ : G → Sp) : Prop :=
  spec ⊆ F ∧ ∀ C ∈ spec, ∃ C₁ ∈ F, ∃ C₂ ∈ F, Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = C ∧
    ∃ A ∈ S, ∃ B ∈ S, Disjoint A B ∧ (∀ g ∈ C₁, σ g ∈ A) ∧ ∀ g ∈ C₂, σ g ∈ B

/-- **Topmost in-range speciation nodes.** For a set of speciation nodes, given by their clusters,
the map $\sigma$ sending each gene to its species and a taxonomic range $R$, the set $N_R$ of the
speciation nodes $s$ with $\sigma(g) \in R$ for every leaf $g$ of $s$ and with no proper ancestor
among the speciation nodes with this property. For $s \in N_R$, the leaf set of $s$ is a
hierarchical orthologous group for $R$.

Source: [A. M. Altenhoff, M. Gil, G. H. Gonnet and C. Dessimoz, *Inferring Hierarchical Orthologous
Groups from Orthologous Gene Pairs* (PLoS ONE 8, 2013, e53786, Methods, Table 1, Algorithm 1
GroupRoots, which constructs this set, and the definition of hierarchical orthologous
groups)][altenhoff2013inferring]. -/
def groupRoots (spec : Finset (Finset G)) (σ : G → Sp) (R : Finset Sp) : Finset (Finset G) :=
  spec.filter fun s => (∀ g ∈ s, σ g ∈ R) ∧ ∀ s' ∈ spec, s ⊂ s' → ¬∀ g ∈ s', σ g ∈ R

/-- **Subtree rooted at a node.** For the clusters $F$ of a forest of gene trees and a node with
cluster $s$, the subtree rooted at that node, given by its clusters: the members of $F$ contained in
$s$.

Source: [A. M. Altenhoff, M. Gil, G. H. Gonnet and C. Dessimoz, *Inferring Hierarchical Orthologous
Groups from Orthologous Gene Pairs* (PLoS ONE 8, 2013, e53786, Methods, the forest of subtrees
rooted at the speciation nodes of a taxonomic range)][altenhoff2013inferring]. -/
def subtree (F : Finset (Finset G)) (s : Finset G) : Finset (Finset G) :=
  F.filter (· ⊆ s)

/-- **Orthology graph.** For the clusters of a forest of gene trees and a set of speciation nodes,
the graph on the genes in which two distinct genes are adjacent when they are orthologous in
Fitch's sense: their last common ancestral gene is a speciation node. Genes of different trees,
which have no common ancestral gene, are never adjacent.

Source: [A. M. Altenhoff, M. Gil, G. H. Gonnet and C. Dessimoz, *Inferring Hierarchical Orthologous
Groups from Orthologous Gene Pairs* (PLoS ONE 8, 2013, e53786, Methods, The Orthology
Graph)][altenhoff2013inferring]. -/
def orthologyGraph (F spec : Finset (Finset G)) : SimpleGraph G where
  Adj g h := g ≠ h ∧ lcaCluster Finset.univ F {g, h} ∈ spec
  symm := ⟨fun _ _ ⟨hne, hmem⟩ => ⟨hne.symm, by rwa [Finset.pair_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- **Vertices of the orthology graph of a taxonomic range.** For the clusters of a forest of gene
trees, a set of speciation nodes, the map $\sigma$ sending each gene to its species and a taxonomic
range $R$, the genes $g$ with $\sigma(g) \in R$ that are orthologous to some gene $h$ with
$\sigma(h) \in R$: the genes of species in $R$ that are not singletons of the orthology graph
induced by these genes.

Source: [A. M. Altenhoff, M. Gil, G. H. Gonnet and C. Dessimoz, *Inferring Hierarchical Orthologous
Groups from Orthologous Gene Pairs* (PLoS ONE 8, 2013, e53786, Methods, The Orthology
Graph)][altenhoff2013inferring]. -/
def orthologyVertices (F spec : Finset (Finset G)) (σ : G → Sp) (R : Finset Sp) : Set G :=
  {g | σ g ∈ R ∧ ∃ h, σ h ∈ R ∧ (orthologyGraph F spec).Adj g h}

/-- **Orthology graph of a taxonomic range.** For the clusters of a forest of gene trees, a set of
speciation nodes, the map $\sigma$ sending each gene to its species and a taxonomic range $R$, the
graph $O_R$: the subgraph of the orthology graph induced by the genes of species in $R$, with
singletons removed.

Source: [A. M. Altenhoff, M. Gil, G. H. Gonnet and C. Dessimoz, *Inferring Hierarchical Orthologous
Groups from Orthologous Gene Pairs* (PLoS ONE 8, 2013, e53786, Methods, The Orthology
Graph)][altenhoff2013inferring]. -/
def rangeOrthologyGraph (F spec : Finset (Finset G)) (σ : G → Sp) (R : Finset Sp) :
    SimpleGraph (orthologyVertices F spec σ R) :=
  (orthologyGraph F spec).induce (orthologyVertices F spec σ R)

variable {F spec : Finset (Finset G)} {S : Finset (Finset Sp)} {σ : G → Sp} {R : Finset Sp}

-- Membership in the last common ancestral gene of two genes.
private theorem mem_lca_iff {g h z : G} :
    z ∈ lcaCluster Finset.univ F {g, h} ↔ ∀ D ∈ F, g ∈ D → h ∈ D → z ∈ D := by
  simp [lcaCluster, Finset.insert_subset_iff]

-- A cluster that is the disjoint union of two clusters is the last common ancestral gene of a gene
-- of the first and a gene of the second.
private theorem lca_eq_of_union (hF : IsGeneForest F) {C C₁ C₂ : Finset G} (hC : C ∈ F)
    (h₁ : C₁ ∈ F) (h₂ : C₂ ∈ F) (hdisj : Disjoint C₁ C₂) (hU : C₁ ∪ C₂ = C) {g h : G}
    (hg : g ∈ C₁) (hh : h ∈ C₂) : lcaCluster Finset.univ F {g, h} = C := by
  ext z
  rw [mem_lca_iff]
  refine ⟨fun hz => hz C hC (hU ▸ Finset.mem_union_left _ hg) (hU ▸ Finset.mem_union_right _ hh),
    fun hz D hD hgD hhD => ?_⟩
  have hsub : ∀ {E : Finset G} {x y : G}, E ∈ F → x ∈ E → x ∈ D → y ∈ D → y ∉ E → E ⊆ D := by
    intro E x y hE hxE hxD hyD hyE
    rcases hF.2.2 E hE D hD with hED | hDE | hdis
    · exact hED
    · exact absurd (hDE hyD) hyE
    · exact absurd hxD (Finset.disjoint_left.mp hdis hxE)
  rw [← hU] at hz
  rcases Finset.mem_union.mp hz with hz | hz
  · exact hsub h₁ hg hgD hhD (Finset.disjoint_right.mp hdisj hh) hz
  · exact hsub h₂ hh hhD hgD (Finset.disjoint_left.mp hdisj hg) hz

omit [DecidableEq Sp] in
-- A gene below one child of a speciation node is orthologous to every gene below the other.
private theorem adj_of_union (hF : IsGeneForest F) (hrec : IsReconciled F spec S σ)
    {C C₁ C₂ : Finset G} (hC : C ∈ spec) (h₁ : C₁ ∈ F) (h₂ : C₂ ∈ F) (hdisj : Disjoint C₁ C₂)
    (hU : C₁ ∪ C₂ = C) ⦃g h : G⦄ (hg : g ∈ C₁) (hh : h ∈ C₂) : (orthologyGraph F spec).Adj g h :=
  ⟨fun he => Finset.disjoint_left.mp hdisj hg (he ▸ hh),
    (lca_eq_of_union hF (hrec.1 hC) h₁ h₂ hdisj hU hg hh).symm ▸ hC⟩

omit [DecidableEq Sp] in
-- The last common ancestral gene of two orthologous genes of species in `R` has all its leaves in
-- `R`: its two children lie in disjoint clades, each meeting the clade `R`.
private theorem inRange_lca [Fintype Sp] (hF : IsGeneForest F) (hrec : IsReconciled F spec S σ)
    (hS : IsHierarchy Finset.univ S) (hR : R ∈ S) {g h : G} (hgR : σ g ∈ R) (hhR : σ h ∈ R)
    (hadj : (orthologyGraph F spec).Adj g h) : ∀ z ∈ lcaCluster Finset.univ F {g, h}, σ z ∈ R := by
  obtain ⟨C₁, h₁, C₂, h₂, hdisj, hU, A, hA, B, hB, hAB, hσ₁, hσ₂⟩ := hrec.2 _ hadj.2
  have hgC : g ∈ C₁ ∪ C₂ := hU ▸ mem_lca_iff.mpr fun _ _ hgD _ => hgD
  have hhC : h ∈ C₁ ∪ C₂ := hU ▸ mem_lca_iff.mpr fun _ _ _ hhD => hhD
  -- Two genes below one child would have their last common ancestral gene below it.
  have hsame : ∀ {E E' : Finset G}, E ∈ F → E' ∈ F → E' ⊆ C₁ ∪ C₂ → Disjoint E E' → g ∈ E →
      h ∈ E → False := by
    intro E E' hE hE' hE'U hEE' hgE hhE
    obtain ⟨x, hx⟩ := hF.1 E' hE'
    have hxE : x ∈ E := mem_lca_iff.mp (hU ▸ hE'U hx) E hE hgE hhE
    exact Finset.disjoint_left.mp hEE' hxE hx
  -- A clade of `S` that meets `R` and is disjoint from another clade meeting `R` lies in `R`.
  have hclade : ∀ {X Y : Finset Sp}, X ∈ S → Disjoint X Y → ∀ {x y : G}, σ x ∈ X → σ y ∈ Y →
      σ x ∈ R → σ y ∈ R → X ⊆ R := by
    intro X Y hX hXY x y hxX hyY hxR hyR
    rcases hS.2.2.2 X hX R hR with hXR | hRX | hdis
    · exact hXR
    · exact absurd hyY (Finset.disjoint_left.mp hXY (hRX hyR))
    · exact absurd hxR (Finset.disjoint_left.mp hdis hxX)
  have hcover : A ⊆ R ∧ B ⊆ R := by
    rcases Finset.mem_union.mp hgC with hg1 | hg2 <;> rcases Finset.mem_union.mp hhC with hh1 | hh2
    · exact (hsame h₁ h₂ Finset.subset_union_right hdisj hg1 hh1).elim
    · exact ⟨hclade hA hAB (hσ₁ g hg1) (hσ₂ h hh2) hgR hhR,
        hclade hB hAB.symm (hσ₂ h hh2) (hσ₁ g hg1) hhR hgR⟩
    · exact ⟨hclade hA hAB (hσ₁ h hh1) (hσ₂ g hg2) hhR hgR,
        hclade hB hAB.symm (hσ₂ g hg2) (hσ₁ h hh1) hgR hhR⟩
    · exact (hsame h₂ h₁ Finset.subset_union_left hdisj.symm hg2 hh2).elim
  intro z hz
  rw [← hU] at hz
  rcases Finset.mem_union.mp hz with hz | hz
  · exact hcover.1 (hσ₁ z hz)
  · exact hcover.2 (hσ₂ z hz)

-- Every speciation node with all its leaves in `R` lies below a node of `N_R`.
private theorem exists_mem_groupRoots_superset {u : Finset G} (hu : u ∈ spec)
    (huR : ∀ z ∈ u, σ z ∈ R) : ∃ s ∈ groupRoots spec σ R, u ⊆ s := by
  obtain ⟨s, hs, hmax⟩ := (spec.filter fun s => (∀ z ∈ s, σ z ∈ R) ∧ u ⊆ s).exists_max_image
    Finset.card ⟨u, Finset.mem_filter.mpr ⟨hu, huR, subset_rfl⟩⟩
  obtain ⟨hs, hsR, hus⟩ := Finset.mem_filter.mp hs
  refine ⟨s, Finset.mem_filter.mpr ⟨hs, hsR, fun s' hs' hss' hs'R => ?_⟩, hus⟩
  exact absurd (hmax s' (Finset.mem_filter.mpr ⟨hs', hs'R, hus.trans hss'.subset⟩))
    (not_le.mpr (Finset.card_lt_card hss'))

-- Two nodes of `N_R` with a common gene are equal.
private theorem eq_of_mem_groupRoots (hF : IsGeneForest F) (hrec : IsReconciled F spec S σ)
    {s s' : Finset G} (hs : s ∈ groupRoots spec σ R) (hs' : s' ∈ groupRoots spec σ R) {g : G}
    (hg : g ∈ s) (hg' : g ∈ s') : s = s' := by
  obtain ⟨hsp, hsR, hstop⟩ := Finset.mem_filter.mp hs
  obtain ⟨hsp', hs'R, hstop'⟩ := Finset.mem_filter.mp hs'
  rcases hF.2.2 s (hrec.1 hsp) s' (hrec.1 hsp') with h | h | h
  · by_contra hne
    exact hstop s' hsp' (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩) hs'R
  · by_contra hne
    exact hstop' s hsp (Finset.ssubset_iff_subset_ne.mpr ⟨h, Ne.symm hne⟩) hsR
  · exact absurd hg' (Finset.disjoint_left.mp h hg)

-- Two orthologous genes of species in `R` lie below a single node of `N_R` (the argument of the
-- proof of the source's Proposition 3).
private theorem exists_mem_groupRoots_of_adj [Fintype Sp] (hF : IsGeneForest F)
    (hrec : IsReconciled F spec S σ) (hS : IsHierarchy Finset.univ S) (hR : R ∈ S) {g h : G}
    (hgR : σ g ∈ R) (hhR : σ h ∈ R) (hadj : (orthologyGraph F spec).Adj g h) :
    ∃ s ∈ groupRoots spec σ R, g ∈ s ∧ h ∈ s := by
  obtain ⟨s, hs, hus⟩ :=
    exists_mem_groupRoots_superset hadj.2 (inRange_lca hF hrec hS hR hgR hhR hadj)
  exact ⟨s, hs, hus (mem_lca_iff.mpr fun _ _ hgD _ => hgD),
    hus (mem_lca_iff.mpr fun _ _ _ hhD => hhD)⟩

-- Two genes of a hierarchical orthologous group are orthologous or have a common ortholog in it.
private theorem adj_or_exists_adj (hF : IsGeneForest F) (hrec : IsReconciled F spec S σ)
    {s : Finset G} (hs : s ∈ groupRoots spec σ R) {g g' : G} (hg : g ∈ s) (hg' : g' ∈ s) :
    (orthologyGraph F spec).Adj g g' ∨
      ∃ k ∈ s, (orthologyGraph F spec).Adj g k ∧ (orthologyGraph F spec).Adj k g' := by
  have hsp := (Finset.mem_filter.mp hs).1
  obtain ⟨C₁, h₁, C₂, h₂, hdisj, hU, -⟩ := hrec.2 s hsp
  have hadj := adj_of_union hF hrec hsp h₁ h₂ hdisj hU
  have hU' : C₂ ∪ C₁ = s := Finset.union_comm C₂ C₁ ▸ hU
  have hadj' := adj_of_union hF hrec hsp h₂ h₁ hdisj.symm hU'
  obtain ⟨k₁, hk₁⟩ := hF.1 C₁ h₁
  obtain ⟨k₂, hk₂⟩ := hF.1 C₂ h₂
  rw [← hU] at hg hg' ⊢
  rcases Finset.mem_union.mp hg with hg | hg <;> rcases Finset.mem_union.mp hg' with hg' | hg'
  · exact Or.inr ⟨k₂, Finset.mem_union_right _ hk₂, hadj hg hk₂, hadj' hk₂ hg'⟩
  · exact Or.inl (hadj hg hg')
  · exact Or.inl (hadj' hg hg')
  · exact Or.inr ⟨k₁, Finset.mem_union_left _ hk₁, hadj' hg hk₁, hadj hk₁ hg'⟩

-- Every gene of a hierarchical orthologous group is a vertex of `O_R`.
private theorem mem_orthologyVertices_of_mem (hF : IsGeneForest F)
    (hrec : IsReconciled F spec S σ) {s : Finset G} (hs : s ∈ groupRoots spec σ R) {g : G}
    (hg : g ∈ s) : g ∈ orthologyVertices F spec σ R := by
  have hsR := (Finset.mem_filter.mp hs).2.1
  rcases adj_or_exists_adj hF hrec hs hg hg with hadj | ⟨k, hk, hadj, -⟩
  · exact absurd rfl hadj.ne
  · exact ⟨hsR g hg, k, hsR k hk, hadj⟩

-- Two vertices of `O_R` are joined by a path exactly when they lie in one hierarchical orthologous
-- group.
private theorem reachable_iff [Fintype Sp] (hF : IsGeneForest F) (hrec : IsReconciled F spec S σ)
    (hS : IsHierarchy Finset.univ S) (hR : R ∈ S) (v w : orthologyVertices F spec σ R) :
    (rangeOrthologyGraph F spec σ R).Reachable v w ↔
      ∃ s ∈ groupRoots spec σ R, v.1 ∈ s ∧ w.1 ∈ s := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil =>
      obtain ⟨hvR, k, hkR, hadj⟩ := (Subtype.prop _ : _ ∈ orthologyVertices F spec σ R)
      obtain ⟨s, hs, hv, -⟩ := exists_mem_groupRoots_of_adj hF hrec hS hR hvR hkR hadj
      exact ⟨s, hs, hv, hv⟩
    | @cons u x y hadj p ih =>
      obtain ⟨s, hs, hx, hy⟩ := ih
      obtain ⟨s', hs', hu', hx'⟩ :=
        exists_mem_groupRoots_of_adj hF hrec hS hR u.2.1 x.2.1 hadj
      exact ⟨s, hs, eq_of_mem_groupRoots hF hrec hs' hs hx' hx ▸ hu', hy⟩
  · rintro ⟨s, hs, hv, hw⟩
    rcases adj_or_exists_adj hF hrec hs hv hw with hadj | ⟨k, hk, h₁, h₂⟩
    · exact SimpleGraph.Adj.reachable (G := rangeOrthologyGraph F spec σ R) hadj
    · let k' : orthologyVertices F spec σ R := ⟨k, mem_orthologyVertices_of_mem hF hrec hs hk⟩
      exact (SimpleGraph.Adj.reachable (G := rangeOrthologyGraph F spec σ R) (v := k') h₁).trans
        (SimpleGraph.Adj.reachable (G := rangeOrthologyGraph F spec σ R) (u := k') h₂)

-- The leaf sets of distinct nodes of `N_R` are disjoint (the source's Proposition 2).
private theorem groupRoots_pairwiseDisjoint (hF : IsGeneForest F)
    (hrec : IsReconciled F spec S σ) :
    (groupRoots spec σ R : Set (Finset G)).PairwiseDisjoint id := fun _ hs _ hs' hne =>
  Finset.disjoint_left.mpr fun _ hg hg' => hne (eq_of_mem_groupRoots hF hrec hs hs' hg hg')

omit [Fintype G] [DecidableEq Sp] in
-- The subtree rooted at a speciation node determines the node, and its clusters cover the node's
-- leaf set (the source's Proposition 2).
private theorem subtree_injOn_and_sup_subtree (hrec : IsReconciled F spec S σ) :
    Set.InjOn (subtree F) (spec : Set (Finset G)) ∧ ∀ s ∈ spec, (subtree F s).sup id = s := by
  have hmem : ∀ s ∈ spec, s ∈ subtree F s := fun s hs =>
    Finset.mem_filter.mpr ⟨hrec.1 hs, subset_rfl⟩
  refine ⟨fun s hs s' hs' h => Finset.Subset.antisymm ?_ ?_, fun s hs => le_antisymm
    (Finset.sup_le fun _ hD => (Finset.mem_filter.mp hD).2) (Finset.le_sup (f := id) (hmem s hs))⟩
  · have h₁ : s ∈ subtree F s' := h ▸ hmem s hs
    exact (Finset.mem_filter.mp h₁).2
  · have h₂ : s' ∈ subtree F s := h.symm ▸ hmem s' hs'
    exact (Finset.mem_filter.mp h₂).2

-- Genes in distinct hierarchical orthologous groups are not orthologous (the source's
-- Proposition 3).
private theorem not_adj_of_mem_groupRoots [Fintype Sp] (hF : IsGeneForest F)
    (hrec : IsReconciled F spec S σ) (hS : IsHierarchy Finset.univ S) (hR : R ∈ S)
    {s s' : Finset G} (hs : s ∈ groupRoots spec σ R) (hs' : s' ∈ groupRoots spec σ R)
    (hne : s ≠ s') {g h : G} (hg : g ∈ s) (hh : h ∈ s') : ¬(orthologyGraph F spec).Adj g h := by
  intro hadj
  obtain ⟨s'', hs'', hg'', hh''⟩ := exists_mem_groupRoots_of_adj hF hrec hS hR
    ((Finset.mem_filter.mp hs).2.1 g hg) ((Finset.mem_filter.mp hs').2.1 h hh) hadj
  exact hne ((eq_of_mem_groupRoots hF hrec hs hs'' hg hg'').trans
    (eq_of_mem_groupRoots hF hrec hs'' hs' hh'' hh))

-- A gene below no node of `N_R` is not a vertex of `O_R`.
private theorem not_mem_orthologyVertices [Fintype Sp] (hF : IsGeneForest F)
    (hrec : IsReconciled F spec S σ) (hS : IsHierarchy Finset.univ S) (hR : R ∈ S) {g : G}
    (hg : ∀ s ∈ groupRoots spec σ R, g ∉ s) : g ∉ orthologyVertices F spec σ R := by
  rintro ⟨hgR, h, hhR, hadj⟩
  obtain ⟨s, hs, hgs, -⟩ := exists_mem_groupRoots_of_adj hF hrec hS hR hgR hhR hadj
  exact hg s hs hgs

-- The nodes of `N_R` correspond to the connected components of `O_R`, each hierarchical
-- orthologous group being the vertex set of its component (the source's Lemma 1).
private theorem exists_equiv_connectedComponent [Fintype Sp] (hF : IsGeneForest F)
    (hrec : IsReconciled F spec S σ) (hS : IsHierarchy Finset.univ S) (hR : R ∈ S) :
    ∃ e : {s // s ∈ groupRoots spec σ R} ≃ (rangeOrthologyGraph F spec σ R).ConnectedComponent,
      ∀ s, Subtype.val '' (e s).supp = (s.1 : Set G) := by
  have hne : ∀ s : {s // s ∈ groupRoots spec σ R}, s.1.Nonempty := fun s =>
    hF.1 _ (hrec.1 (Finset.mem_filter.mp s.2).1)
  let rep : {s // s ∈ groupRoots spec σ R} → orthologyVertices F spec σ R := fun s =>
    ⟨(hne s).choose, mem_orthologyVertices_of_mem hF hrec s.2 (hne s).choose_spec⟩
  have hrep : ∀ s, (rep s).1 ∈ s.1 := fun s => (hne s).choose_spec
  have hcomp : ∀ s w, (rangeOrthologyGraph F spec σ R).connectedComponentMk w =
      (rangeOrthologyGraph F spec σ R).connectedComponentMk (rep s) ↔ w.1 ∈ s.1 := by
    intro s w
    rw [SimpleGraph.ConnectedComponent.eq, reachable_iff hF hrec hS hR]
    exact ⟨fun ⟨s', hs', hw, hr⟩ => eq_of_mem_groupRoots hF hrec hs' s.2 hr (hrep s) ▸ hw,
      fun hw => ⟨s.1, s.2, hw, hrep s⟩⟩
  have hsupp : ∀ s, Subtype.val '' ((rangeOrthologyGraph F spec σ R).connectedComponentMk
      (rep s)).supp = (s.1 : Set G) := by
    intro s
    ext x
    simp only [Set.mem_image, SimpleGraph.ConnectedComponent.mem_supp_iff, Finset.mem_coe]
    exact ⟨fun ⟨w, hw, hwx⟩ => hwx ▸ (hcomp s w).mp hw,
      fun hx => ⟨⟨x, mem_orthologyVertices_of_mem hF hrec s.2 hx⟩, (hcomp s _).mpr hx, rfl⟩⟩
  refine ⟨Equiv.ofBijective (fun s => (rangeOrthologyGraph F spec σ R).connectedComponentMk (rep s))
    ⟨fun s s' hss' => Subtype.ext (eq_of_mem_groupRoots hF hrec s.2 s'.2 (hrep s)
      ((hcomp s' (rep s)).mp hss')), fun c => c.ind fun v => ?_⟩, hsupp⟩
  obtain ⟨hvR, k, hkR, hadj⟩ := (Subtype.prop v : v.1 ∈ orthologyVertices F spec σ R)
  obtain ⟨s, hs, hv, -⟩ := exists_mem_groupRoots_of_adj hF hrec hS hR hvR hkR hadj
  exact ⟨⟨s, hs⟩, ((hcomp ⟨s, hs⟩ v).mpr hv).symm⟩

omit [DecidableEq Sp] in
-- Vertices of `O_R` joined by a path are joined by a path of at most two edges (the source's
-- Lemma 2).
private theorem edist_le_two [Fintype Sp] (hF : IsGeneForest F) (hrec : IsReconciled F spec S σ)
    (hS : IsHierarchy Finset.univ S) (hR : R ∈ S) {v w : orthologyVertices F spec σ R}
    (h : (rangeOrthologyGraph F spec σ R).Reachable v w) :
    (rangeOrthologyGraph F spec σ R).edist v w ≤ 2 := by
  classical
  obtain ⟨s, hs, hv, hw⟩ := (reachable_iff hF hrec hS hR v w).mp h
  rcases adj_or_exists_adj hF hrec hs hv hw with hadj | ⟨k, hk, h₁, h₂⟩
  · have hadj' : (rangeOrthologyGraph F spec σ R).Adj v w := hadj
    exact (SimpleGraph.edist_le (hadj'.toWalk)).trans (by simp)
  · let k' : orthologyVertices F spec σ R := ⟨k, mem_orthologyVertices_of_mem hF hrec hs hk⟩
    have h₁' : (rangeOrthologyGraph F spec σ R).Adj v k' := h₁
    have h₂' : (rangeOrthologyGraph F spec σ R).Adj k' w := h₂
    exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons h₁' h₂'.toWalk)).trans (by simp)

/-- **Hierarchical orthologous groups as components of the orthology graph.** Let the genes and the
species form finite sets. Let $F$ be the clusters of a forest of rooted gene trees with no unary
node whose leaves are the genes, each gene in exactly one tree, and whose inner nodes are speciation
or duplication nodes, the speciation nodes being reconciled with a species tree $S$: each has two
children, whose genes lie in species of two disjoint clades. Two genes are orthologous when their
last common ancestral gene is a speciation node. Let $R$ be a clade of $S$, a taxonomic range, and
$\sigma$ the map sending each gene to its species. Let $N_R$ be the set of speciation nodes $s$ with
$\sigma(g) \in R$ for every leaf $g$ of $s$ and with no proper ancestor with this property; the leaf
sets of its nodes are the hierarchical orthologous groups (HOGs) for $R$. Let $O_R$ be the subgraph
of the orthology graph induced by the genes of species in $R$, with singletons removed.

1. (Proposition.) The map sending a node of $N_R$ to the subtree rooted at it is injective, and the
   leaves of that subtree form the HOG of the node: the maps between $N_R$, these subtrees and the
   HOGs for $R$ are bijections. Distinct nodes of $N_R$ have disjoint HOGs, and two genes in
   distinct HOGs for $R$ are not orthologous.
2. A gene that lies below no node of $N_R$, and so in no HOG for $R$, is not a vertex of $O_R$.
3. (Lemma 1.) There is a one-to-one correspondence between $N_R$, and so the HOGs for $R$, and the
   connected components of $O_R$, under which each HOG is the vertex set of its component.
4. (Lemma 2.) Any two vertices of $O_R$ joined by a path are joined by a path of at most two edges:
   every connected component of $O_R$ has diameter at most $2$.

Source: [A. M. Altenhoff, M. Gil, G. H. Gonnet and C. Dessimoz, *Inferring Hierarchical Orthologous
Groups from Orthologous Gene Pairs* (PLoS ONE 8, 2013, e53786, Methods, pp. 3-5: items 1, 3 and 4
are its Propositions 2 and 3 and Lemmas 1 and 2, with their proofs, stated there for a taxonomic
range of at least two species and an orthology graph in which every gene has an ortholog, except the
disjointness in item 1, which is derived here from its Proposition 1; item 2, a step of its proof of
Lemma 1, is derived here by the argument of its proof of Proposition 3)][altenhoff2013inferring]. -/
theorem hierarchicalOrthologousGroups [Fintype Sp] (hF : IsGeneForest F)
    (hrec : IsReconciled F spec S σ) (hS : IsHierarchy Finset.univ S) (hR : R ∈ S) :
    (Set.InjOn (subtree F) (groupRoots spec σ R : Set (Finset G)) ∧
      (∀ s ∈ groupRoots spec σ R, (subtree F s).sup id = s) ∧
      (groupRoots spec σ R : Set (Finset G)).PairwiseDisjoint id ∧
      ∀ s ∈ groupRoots spec σ R, ∀ s' ∈ groupRoots spec σ R, s ≠ s' → ∀ g ∈ s, ∀ h ∈ s',
        ¬(orthologyGraph F spec).Adj g h) ∧
    (∀ g, (∀ s ∈ groupRoots spec σ R, g ∉ s) → g ∉ orthologyVertices F spec σ R) ∧
    (∃ e : {s // s ∈ groupRoots spec σ R} ≃ (rangeOrthologyGraph F spec σ R).ConnectedComponent,
      ∀ s, Subtype.val '' (e s).supp = (s.1 : Set G)) ∧
    ∀ v w, (rangeOrthologyGraph F spec σ R).Reachable v w →
      (rangeOrthologyGraph F spec σ R).edist v w ≤ 2 := by
  have hsub : (groupRoots spec σ R : Set (Finset G)) ⊆ spec := fun _ hs =>
    (Finset.mem_filter.mp hs).1
  obtain ⟨hinj, hsup⟩ := subtree_injOn_and_sup_subtree hrec
  exact ⟨⟨hinj.mono hsub, fun s hs => hsup s (hsub hs), groupRoots_pairwiseDisjoint hF hrec,
    fun _ hs _ hs' hne _ hg _ hh => not_adj_of_mem_groupRoots hF hrec hS hR hs hs' hne hg hh⟩,
    fun _ hg => not_mem_orthologyVertices hF hrec hS hR hg,
    exists_equiv_connectedComponent hF hrec hS hR, fun _ _ => edist_le_two hF hrec hS hR⟩

end Domains.Biology.Phylogenetics.HierarchicalOrthologousGroups
