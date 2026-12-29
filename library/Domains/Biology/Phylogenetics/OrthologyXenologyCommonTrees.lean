/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsLCA
public import Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories

/-!
# Common trees explaining orthology and xenology maps

A rooted phylogenetic tree on a finite set of genes, with labels on its inner vertices, explains a
map from ordered pairs of distinct genes to vertex labels when every pair is sent to the label of
its last common ancestor; with labels on its edges, it explains a map to sets of colours when every
pair $(x, y)$ is sent to the colours found on the path from the last common ancestor down to $y$ (a
Fitch map). This module defines these explanations, symbolic ultrametrics, Fitch maps,
least-resolved trees, tree-like pairs of maps and two constraints on the labels, and proves that
refinements of explaining trees carry labels that explain the same maps.

## Main definitions

* `ExplainsSymbols` and `IsSymbolicUltrametric`; `IsLeastResolvedSymbolic`.
* `ExplainsTransfers`, `IsFitchMap`, `LabelRefines` and `IsLeastResolvedFitch`.
* `IsTreeLike` and `IsLeastResolvedPair`.
* `SatisfiesC`, `SatisfiesC1` and `IsConstrainedTreeLike`.
* `symbolExtension` and `fitchExtension`: the labels that a refinement inherits.
* `Cost.input` and `Cost.Outputs`: the input layout and the correct final memories of a program of
  the unit-cost real RAM that decides tree-likeness and builds the least-resolved tree.

## Main results

* `explainsSymbols_symbolExtension` and `explainsTransfers_fitchExtension`: a refinement of a tree
  that explains a map explains it with the inherited labels.
* `ExplainsSymbols.eq_of_two_le_card`: vertex labels that explain a map on a tree agree on every
  inner vertex.
* `isTreeLike_of_isHierarchy_union`: two maps explained by families of clusters whose union is a
  hierarchy form a tree-like pair.

## Conventions

A rooted phylogenetic tree on the genes `α`, a finite type, is encoded by its clusters, a hierarchy
`H` on `Finset.univ` (`Cslib.Bioinformatics.Phylogenetics.Splits.IsHierarchy`): its inner vertices
are the clusters with at least two elements, and the edge above a non-root cluster `C` is the
edge from the parent of `C` to `C`. Labels are maps defined on all sets of genes, of which only
the values on these clusters matter. The last common ancestor of genes `x` and `y` is the cluster
`Domains.Biology.Phylogenetics.RobinsonFouldsLCA.lcaCluster Finset.univ H {x, y}`, and the edges
on the path from it down to `y` are the edges above the clusters that contain `y` but not `x`.
The children of a vertex are given by
`Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories.children`.

## References

* [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology and
  Xenology Data in a Common Phylogenetic Tree*, arXiv:2107.01893v1 (2021)
  (not read; unverified)][hellmuth2021combining]
-/

public section

namespace Domains.Biology.Phylogenetics.OrthologyXenologyCommonTrees

open Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.Phylogenetics.RobinsonFouldsLCA (lcaCluster)
open Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories (children)

variable {α : Type*} [Fintype α] [DecidableEq α] {M N : Type*}

/-- **Tree explaining a symbolic map.** A rooted phylogenetic tree on the genes, given by its
hierarchy of clusters $H$, with a labeling $t$ of its inner vertices, explains a map $\delta$ from
ordered pairs of distinct genes to labels if $t(\operatorname{lca}(x, y)) = \delta(x, y)$ for all
distinct genes $x$ and $y$, where $\operatorname{lca}(x, y)$ is the last common ancestor of $x$ and
$y$.

Source: [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology
and Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1, 2021, Section 2.2, Definition
1) (not read; unverified)][hellmuth2021combining]. -/
def ExplainsSymbols (H : Finset (Finset α)) (t : Finset α → M) (δ : α → α → M) : Prop :=
  ∀ x y, x ≠ y → t (lcaCluster Finset.univ H {x, y}) = δ x y

-- Unfolds `ExplainsSymbols`.
theorem explainsSymbols_iff {H : Finset (Finset α)} {t : Finset α → M} {δ : α → α → M} :
    ExplainsSymbols H t δ ↔ ∀ x y, x ≠ y → t (lcaCluster Finset.univ H {x, y}) = δ x y :=
  Iff.rfl

/-- **Symbolic ultrametric.** A map $\delta$ from ordered pairs of distinct genes to labels is a
symbolic ultrametric if (i) $\delta(x, y) = \delta(y, x)$ for all distinct genes $x$ and $y$; (ii)
for all pairwise distinct genes $u, v, x, y$, the pattern
$\delta(x, y) = \delta(y, u) = \delta(u, v) \neq \delta(y, v) = \delta(x, v) = \delta(x, u)$ does
not occur; and (iii) for all pairwise distinct genes $u, v, x$, the labels $\delta(u, v)$,
$\delta(u, x)$ and $\delta(v, x)$ take at most two values.

Source: [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology
and Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1, 2021, Section 2.2, the
paragraph after Definition 1, crediting its reference 2 (not read; unverified))
(not read; unverified)][hellmuth2021combining], which states the three conditions together for
pairwise distinct genes $u, v, x, y$. -/
def IsSymbolicUltrametric (δ : α → α → M) : Prop :=
  (∀ x y, x ≠ y → δ x y = δ y x) ∧
    (∀ u v x y, u ≠ v → u ≠ x → u ≠ y → v ≠ x → v ≠ y → x ≠ y →
      ¬(δ x y = δ y u ∧ δ y u = δ u v ∧ δ u v ≠ δ y v ∧ δ y v = δ x v ∧ δ x v = δ x u)) ∧
    ∀ u v x, u ≠ v → u ≠ x → v ≠ x → δ u v = δ u x ∨ δ u v = δ v x ∨ δ u x = δ v x

-- Unfolds `IsSymbolicUltrametric`.
omit [Fintype α] [DecidableEq α] in
theorem isSymbolicUltrametric_iff {δ : α → α → M} :
    IsSymbolicUltrametric δ ↔ (∀ x y, x ≠ y → δ x y = δ y x) ∧
      (∀ u v x y, u ≠ v → u ≠ x → u ≠ y → v ≠ x → v ≠ y → x ≠ y →
        ¬(δ x y = δ y u ∧ δ y u = δ u v ∧ δ u v ≠ δ y v ∧ δ y v = δ x v ∧ δ x v = δ x u)) ∧
      ∀ u v x, u ≠ v → u ≠ x → v ≠ x → δ u v = δ u x ∨ δ u v = δ v x ∨ δ u x = δ v x :=
  Iff.rfl

/-- **Least-resolved tree of a symbolic map.** A rooted phylogenetic tree on the genes, given by
its hierarchy of clusters $H$, is least resolved for a map $\delta$ from ordered pairs of distinct
genes to labels if it explains $\delta$ with some labeling of its inner vertices and no tree
obtained from it by contracting inner edges does, that is, no hierarchy $H' \subseteq H$ other than
$H$.

Source: [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology
and Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1, 2021, Section 1, where least
resolved means minimal under edge contraction, Section 2.2, the paragraph after Definition 1, and
Lemma 2) (not read; unverified)][hellmuth2021combining]. -/
def IsLeastResolvedSymbolic (H : Finset (Finset α)) (δ : α → α → M) : Prop :=
  IsHierarchy Finset.univ H ∧ (∃ t : Finset α → M, ExplainsSymbols H t δ) ∧
    ∀ H', IsHierarchy Finset.univ H' → H' ⊆ H → (∃ t : Finset α → M, ExplainsSymbols H' t δ) →
      H' = H

-- Unfolds `IsLeastResolvedSymbolic`.
theorem isLeastResolvedSymbolic_iff {H : Finset (Finset α)} {δ : α → α → M} :
    IsLeastResolvedSymbolic H δ ↔ IsHierarchy Finset.univ H ∧
      (∃ t : Finset α → M, ExplainsSymbols H t δ) ∧
      ∀ H', IsHierarchy Finset.univ H' → H' ⊆ H → (∃ t : Finset α → M, ExplainsSymbols H' t δ) →
        H' = H :=
  Iff.rfl

/-- **Tree explaining a transfer map.** A rooted phylogenetic tree on the genes, given by its
hierarchy of clusters $H$, with a labeling $l$ of its edges by finite sets of colours, explains a
map $\varepsilon$ from ordered pairs of distinct genes to finite sets of colours if, for all
distinct genes $x$ and $y$ and every colour $k$, $k \in \varepsilon(x, y)$ exactly when $k \in l(e)$
for some edge $e$ on the path from the last common ancestor of $x$ and $y$ down to $y$. These edges
are the edges above the clusters that contain $y$ but not $x$, and $l(C)$ is the label of the edge
above $C$.

Source: [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology
and Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1, 2021, Section 2.3, Definition
2) (not read; unverified)][hellmuth2021combining]. -/
def ExplainsTransfers (H : Finset (Finset α)) (l : Finset α → Finset N)
    (ε : α → α → Finset N) : Prop :=
  ∀ x y, x ≠ y → ∀ k, k ∈ ε x y ↔ ∃ C ∈ H, y ∈ C ∧ x ∉ C ∧ k ∈ l C

-- Unfolds `ExplainsTransfers`.
omit [Fintype α] [DecidableEq α] in
theorem explainsTransfers_iff {H : Finset (Finset α)} {l : Finset α → Finset N}
    {ε : α → α → Finset N} :
    ExplainsTransfers H l ε ↔ ∀ x y, x ≠ y → ∀ k, k ∈ ε x y ↔ ∃ C ∈ H, y ∈ C ∧ x ∉ C ∧ k ∈ l C :=
  Iff.rfl

/-- **Fitch map.** A map $\varepsilon$ from ordered pairs of distinct genes to finite sets of
colours is a Fitch map if some rooted phylogenetic tree on the genes, with some labeling of its
edges, explains it.

Source: [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology
and Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1, 2021, Section 2.3, the
paragraph after Definition 2) (not read; unverified)][hellmuth2021combining]. -/
def IsFitchMap (ε : α → α → Finset N) : Prop :=
  ∃ H l, IsHierarchy Finset.univ H ∧ ExplainsTransfers H l ε

-- Unfolds `IsFitchMap`.
omit [DecidableEq α] in
theorem isFitchMap_iff {ε : α → α → Finset N} :
    IsFitchMap ε ↔ ∃ H l, IsHierarchy Finset.univ H ∧ ExplainsTransfers H l ε :=
  Iff.rfl

/-- **Refinement of edge-labeled trees.** For rooted phylogenetic trees on the genes, given by
hierarchies of clusters $H'$ and $H$ with edge labelings $l'$ and $l$, $(H, l)$ refines $(H', l')$
if every cluster of $H'$ is a cluster of $H$ and $l'(C) \subseteq l(C)$ for every cluster $C$ of
$H'$ other than the set of all genes, that is, for the edge above $C$.

Source: [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology
and Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1, 2021, Section 2.3, the
paragraph before Proposition 1) (not read; unverified)][hellmuth2021combining]. -/
def LabelRefines (H' : Finset (Finset α)) (l' : Finset α → Finset N) (H : Finset (Finset α))
    (l : Finset α → Finset N) : Prop :=
  H' ⊆ H ∧ ∀ C ∈ H', C ≠ Finset.univ → l' C ⊆ l C

-- Unfolds `LabelRefines`.
omit [DecidableEq α] in
theorem labelRefines_iff {H' : Finset (Finset α)} {l' : Finset α → Finset N}
    {H : Finset (Finset α)} {l : Finset α → Finset N} :
    LabelRefines H' l' H l ↔ H' ⊆ H ∧ ∀ C ∈ H', C ≠ Finset.univ → l' C ⊆ l C :=
  Iff.rfl

/-- **Least-resolved tree of a Fitch map.** A rooted phylogenetic tree on the genes, given by its
hierarchy of clusters $H$, with an edge labeling $l$ is least resolved for a map $\varepsilon$ from
ordered pairs of distinct genes to finite sets of colours if it explains $\varepsilon$ and every
edge-labeled tree that explains $\varepsilon$ and is refined by $(H, l)$ has the same clusters and
the same labels on the edges, so that neither edges can be contracted nor labels removed.

Source: [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology
and Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1, 2021, Section 2.3, the
paragraph after Definition 2, and Proposition 1, crediting its reference 12 (not read; unverified))
(not read; unverified)][hellmuth2021combining]. -/
def IsLeastResolvedFitch (H : Finset (Finset α)) (l : Finset α → Finset N)
    (ε : α → α → Finset N) : Prop :=
  IsHierarchy Finset.univ H ∧ ExplainsTransfers H l ε ∧
    ∀ H' l', IsHierarchy Finset.univ H' → ExplainsTransfers H' l' ε → LabelRefines H' l' H l →
      H' = H ∧ ∀ C ∈ H, C ≠ Finset.univ → l' C = l C

-- Unfolds `IsLeastResolvedFitch`.
omit [DecidableEq α] in
theorem isLeastResolvedFitch_iff {H : Finset (Finset α)} {l : Finset α → Finset N}
    {ε : α → α → Finset N} :
    IsLeastResolvedFitch H l ε ↔ IsHierarchy Finset.univ H ∧ ExplainsTransfers H l ε ∧
      ∀ H' l', IsHierarchy Finset.univ H' → ExplainsTransfers H' l' ε → LabelRefines H' l' H l →
        H' = H ∧ ∀ C ∈ H, C ≠ Finset.univ → l' C = l C :=
  Iff.rfl

/-- **Total edge label size.** For a rooted phylogenetic tree on the genes, given by its hierarchy
of clusters $H$, with an edge labeling $l$, the number $\sum_e |l(e)|$ of colours on its edges: the
sum of $|l(C)|$ over the clusters $C$ of $H$ other than the set of all genes.

Source: [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology
and Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1, 2021, Section 2.3, Proposition
1 and Corollary 2) (not read; unverified)][hellmuth2021combining]. -/
def labelWeight (H : Finset (Finset α)) (l : Finset α → Finset N) : ℕ :=
  ∑ C ∈ H.erase Finset.univ, (l C).card

-- Unfolds `labelWeight`.
theorem labelWeight_def (H : Finset (Finset α)) (l : Finset α → Finset N) :
    labelWeight H l = ∑ C ∈ H.erase Finset.univ, (l C).card := by
  unfold labelWeight
  rfl

/-- **Tree-like pair of maps.** A map $\delta$ from ordered pairs of distinct genes to labels and a
map $\varepsilon$ from ordered pairs of distinct genes to finite sets of colours form a tree-like
pair if a single rooted phylogenetic tree on the genes, with a labeling $t$ of its inner vertices
and a labeling $l$ of its edges, explains $\delta$ with $t$ and $\varepsilon$ with $l$.

Source: [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology
and Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1, 2021, Section 3, Definition
3) (not read; unverified)][hellmuth2021combining]. -/
def IsTreeLike (δ : α → α → M) (ε : α → α → Finset N) : Prop :=
  ∃ H t l, IsHierarchy Finset.univ H ∧ ExplainsSymbols H t δ ∧ ExplainsTransfers H l ε

-- Unfolds `IsTreeLike`.
theorem isTreeLike_iff {δ : α → α → M} {ε : α → α → Finset N} :
    IsTreeLike δ ε ↔
      ∃ H t l, IsHierarchy Finset.univ H ∧ ExplainsSymbols H t δ ∧ ExplainsTransfers H l ε :=
  Iff.rfl

/-- **Least-resolved tree of a pair of maps.** A rooted phylogenetic tree on the genes, given by
its hierarchy of clusters $H$, with a labeling $t$ of its inner vertices and an edge labeling $l$,
is least resolved for a map $\delta$ to labels and a map $\varepsilon$ to finite sets of colours if
it explains $\delta$ with $t$ and $\varepsilon$ with $l$, and every tree that explains both maps and
whose edge-labeled tree is refined by $(H, l)$ has the same clusters and the same labels on the
edges, so that neither edges can be contracted nor labels removed.

Source: [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology
and Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1, 2021, Section 3, Theorem 1)
(not read; unverified)][hellmuth2021combining], which asks that no edge can be contracted and takes
the edge labeling of least total size. -/
def IsLeastResolvedPair (H : Finset (Finset α)) (t : Finset α → M) (l : Finset α → Finset N)
    (δ : α → α → M) (ε : α → α → Finset N) : Prop :=
  IsHierarchy Finset.univ H ∧ ExplainsSymbols H t δ ∧ ExplainsTransfers H l ε ∧
    ∀ H' t' l', IsHierarchy Finset.univ H' → ExplainsSymbols H' t' δ → ExplainsTransfers H' l' ε →
      LabelRefines H' l' H l → H' = H ∧ ∀ C ∈ H, C ≠ Finset.univ → l' C = l C

-- Unfolds `IsLeastResolvedPair`.
theorem isLeastResolvedPair_iff {H : Finset (Finset α)} {t : Finset α → M}
    {l : Finset α → Finset N} {δ : α → α → M} {ε : α → α → Finset N} :
    IsLeastResolvedPair H t l δ ε ↔
      IsHierarchy Finset.univ H ∧ ExplainsSymbols H t δ ∧ ExplainsTransfers H l ε ∧
        ∀ H' t' l', IsHierarchy Finset.univ H' → ExplainsSymbols H' t' δ →
          ExplainsTransfers H' l' ε → LabelRefines H' l' H l →
            H' = H ∧ ∀ C ∈ H, C ≠ Finset.univ → l' C = l C :=
  Iff.rfl

/-- **Condition (C).** A rooted phylogenetic tree on the genes, given by its hierarchy of clusters
$H$, with an edge labeling $l$ satisfies condition (C) if every inner vertex has a child whose edge
carries the empty label: every cluster $C$ of $H$ with at least two genes has a child $D$, a maximal
cluster of $H$ strictly inside $C$, with $l(D) = \emptyset$.

Source: [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology
and Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1, 2021, Section 4, condition
(C)) (not read; unverified)][hellmuth2021combining]. -/
def SatisfiesC (H : Finset (Finset α)) (l : Finset α → Finset N) : Prop :=
  ∀ C ∈ H, 2 ≤ C.card → ∃ D ∈ children H C, l D = ∅

-- Unfolds `SatisfiesC`.
omit [Fintype α] in
theorem satisfiesC_iff {H : Finset (Finset α)} {l : Finset α → Finset N} :
    SatisfiesC H l ↔ ∀ C ∈ H, 2 ≤ C.card → ∃ D ∈ children H C, l D = ∅ :=
  Iff.rfl

/-- **Condition (C1).** For a set $M_0$ of vertex labels, a rooted phylogenetic tree on the genes,
given by its hierarchy of clusters $H$, with a labeling $t$ of its inner vertices and an edge
labeling $l$ satisfies condition (C1) if every edge below an inner vertex whose label lies in $M_0$
carries the empty label: $l(D) = \emptyset$ for every child $D$, a maximal cluster of $H$ strictly
inside $C$, of every cluster $C$ of $H$ with at least two genes and $t(C) \in M_0$.

Source: [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology
and Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1, 2021, Section 4, Definition 4,
condition (C1)) (not read; unverified)][hellmuth2021combining]. -/
def SatisfiesC1 (H : Finset (Finset α)) (t : Finset α → M) (l : Finset α → Finset N)
    (M₀ : Set M) : Prop :=
  ∀ C ∈ H, 2 ≤ C.card → t C ∈ M₀ → ∀ D ∈ children H C, l D = ∅

-- Unfolds `SatisfiesC1`.
omit [Fintype α] in
theorem satisfiesC1_iff {H : Finset (Finset α)} {t : Finset α → M} {l : Finset α → Finset N}
    {M₀ : Set M} :
    SatisfiesC1 H t l M₀ ↔ ∀ C ∈ H, 2 ≤ C.card → t C ∈ M₀ → ∀ D ∈ children H C, l D = ∅ :=
  Iff.rfl

/-- **Constrained tree-like pair of maps.** For a set $M_0$ of vertex labels, a map $\delta$ to
labels and a map $\varepsilon$ to finite sets of colours form an $M_0$-tree-like pair if a single
rooted phylogenetic tree on the genes, with a labeling $t$ of its inner vertices and an edge
labeling $l$, explains $\delta$ with $t$ and $\varepsilon$ with $l$ and satisfies conditions (C) and
(C1).

Source: [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology
and Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1, 2021, Section 4, Definition
4) (not read; unverified)][hellmuth2021combining]. -/
def IsConstrainedTreeLike (M₀ : Set M) (δ : α → α → M) (ε : α → α → Finset N) : Prop :=
  ∃ H t l, IsHierarchy Finset.univ H ∧ ExplainsSymbols H t δ ∧ ExplainsTransfers H l ε ∧
    SatisfiesC H l ∧ SatisfiesC1 H t l M₀

-- Unfolds `IsConstrainedTreeLike`.
theorem isConstrainedTreeLike_iff {M₀ : Set M} {δ : α → α → M} {ε : α → α → Finset N} :
    IsConstrainedTreeLike M₀ δ ε ↔ ∃ H t l, IsHierarchy Finset.univ H ∧ ExplainsSymbols H t δ ∧
      ExplainsTransfers H l ε ∧ SatisfiesC H l ∧ SatisfiesC1 H t l M₀ :=
  Iff.rfl

/-- **Vertex labels inherited by a refinement.** For a family $H$ of sets of genes and a labeling
$t$ of sets of genes, the labeling that gives each set $C$ of genes the label under $t$ of the
intersection of the members of $H$ containing $C$; when $H$ is a hierarchy on the genes and $C$ is
nonempty, this is the smallest cluster of $H$ containing $C$.

Source: [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology
and Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1, 2021, Section 2.2, proof of
Lemma 2) (not read; unverified)][hellmuth2021combining]. -/
def symbolExtension (H : Finset (Finset α)) (t : Finset α → M) : Finset α → M :=
  fun C => t (lcaCluster Finset.univ H C)

-- Unfolds `symbolExtension`.
theorem symbolExtension_apply (H : Finset (Finset α)) (t : Finset α → M) (C : Finset α) :
    symbolExtension H t C = t (lcaCluster Finset.univ H C) := by
  unfold symbolExtension
  rfl

/-- **Edge labels inherited by a refinement.** For a family $H$ of sets of genes and a labeling $l$
of sets of genes by finite sets of colours, the labeling that gives each member $C$ of $H$ the label
$l(C)$ and every other set the empty label.

Source: [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology
and Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1, 2021, Section 2.3, Equation
(1) in the proof of Lemma 3) (not read; unverified)][hellmuth2021combining]. -/
def fitchExtension (H : Finset (Finset α)) (l : Finset α → Finset N) : Finset α → Finset N :=
  fun C => if C ∈ H then l C else ∅

-- Unfolds `fitchExtension`.
omit [Fintype α] in
theorem fitchExtension_apply (H : Finset (Finset α)) (l : Finset α → Finset N) (C : Finset α) :
    fitchExtension H l C = if C ∈ H then l C else ∅ := by
  unfold fitchExtension
  rfl

-- Membership in the cluster of the last common ancestor, on all genes.
private theorem mem_lcaCluster_univ {H : Finset (Finset α)} {C : Finset α} {z : α} :
    z ∈ lcaCluster Finset.univ H C ↔ ∀ D ∈ H, C ⊆ D → z ∈ D := by
  simp [lcaCluster]

-- In a refinement, the smallest coarse cluster containing two genes is the smallest coarse
-- cluster containing their fine last common ancestor.
private theorem lcaCluster_lcaCluster {H H' : Finset (Finset α)} (h : H' ⊆ H) (x y : α) :
    lcaCluster Finset.univ H' (lcaCluster Finset.univ H {x, y}) =
      lcaCluster Finset.univ H' {x, y} := by
  have hpair : ({x, y} : Finset α) ⊆ lcaCluster Finset.univ H {x, y} := fun w hw =>
    mem_lcaCluster_univ.mpr fun _ _ hD => hD hw
  ext z
  rw [mem_lcaCluster_univ, mem_lcaCluster_univ]
  exact forall₂_congr fun D hD => imp_congr_left
    ⟨hpair.trans, fun hxy _ hw => mem_lcaCluster_univ.mp hw D (h hD) hxy⟩

/-- **Refinements explain symbolic maps with the inherited labels.** Let $H' \subseteq H$ be
families of sets of genes. If $H'$ explains a map $\delta$ with a labeling $t$, then $H$ explains
$\delta$ with the labeling that gives each set the label under $t$ of the intersection of the
members of $H'$ containing it.

Source: derived here, by the argument of the converse direction of the proof of Lemma 2 in [M.
Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology and
Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1, 2021, Section 2.2)
(not read; unverified)][hellmuth2021combining], which takes for $H'$ the least-resolved tree. -/
theorem explainsSymbols_symbolExtension {H H' : Finset (Finset α)} {t : Finset α → M}
    {δ : α → α → M} (hsub : H' ⊆ H) (h : ExplainsSymbols H' t δ) :
    ExplainsSymbols H (symbolExtension H' t) δ := fun x y hxy => by
  rw [symbolExtension, lcaCluster_lcaCluster hsub]
  exact h x y hxy

omit [Fintype α] in
/-- **Refinements explain Fitch maps with the inherited labels.** Let $H' \subseteq H$ be families
of sets of genes. If $H'$ explains a map $\varepsilon$ with an edge labeling $l$, then $H$ explains
$\varepsilon$ with the labeling that keeps $l$ on the members of $H'$ and gives every other set the
empty label.

Source: derived here, by the argument of the claim in the proof of Lemma 3 in [M. Hellmuth, M.
Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology and Xenology Data in a
Common Phylogenetic Tree* (arXiv:2107.01893v1, 2021, Section 2.3)
(not read; unverified)][hellmuth2021combining], which takes for $H'$ the least-resolved tree. -/
theorem explainsTransfers_fitchExtension {H H' : Finset (Finset α)} {l : Finset α → Finset N}
    {ε : α → α → Finset N} (hsub : H' ⊆ H) (h : ExplainsTransfers H' l ε) :
    ExplainsTransfers H (fitchExtension H' l) ε := by
  intro x y hxy k
  rw [h x y hxy k]
  constructor
  · rintro ⟨C, hC, hy, hx, hk⟩
    exact ⟨C, hsub hC, hy, hx, by simpa [fitchExtension, hC] using hk⟩
  · rintro ⟨C, -, hy, hx, hk⟩
    by_cases hC : C ∈ H'
    · exact ⟨C, hC, hy, hx, by simpa [fitchExtension, hC] using hk⟩
    · simp [fitchExtension, hC] at hk

-- Every cluster with at least two genes is the last common ancestor of two of them: a gene `x`
-- of the cluster and a gene outside the largest smaller cluster containing `x`.
private theorem exists_lcaCluster_eq {H : Finset (Finset α)} (hH : IsHierarchy Finset.univ H)
    {C : Finset α} (hC : C ∈ H) (h2 : 2 ≤ C.card) :
    ∃ x y, x ≠ y ∧ lcaCluster Finset.univ H {x, y} = C := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  have hxC : ({x} : Finset α) ⊂ C :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hx, fun he => by
      rw [← he, Finset.card_singleton] at h2
      omega⟩
  obtain ⟨D, hD, hmax⟩ := (H.filter fun D => x ∈ D ∧ D ⊂ C).exists_max_image Finset.card
    ⟨{x}, Finset.mem_filter.mpr ⟨hH.2.2.1 x (Finset.mem_univ x), Finset.mem_singleton_self x, hxC⟩⟩
  obtain ⟨hDH, hxD, hDC⟩ := Finset.mem_filter.mp hD
  obtain ⟨y, hyC, hyD⟩ := Finset.exists_of_ssubset hDC
  refine ⟨x, y, fun h => hyD (h ▸ hxD), Finset.Subset.antisymm (fun z hz => ?_) fun z hz => ?_⟩
  · exact mem_lcaCluster_univ.mp hz C hC
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hyC))
  refine mem_lcaCluster_univ.mpr fun E hE hxyE => ?_
  have hxE : x ∈ E := hxyE (Finset.mem_insert_self x {y})
  have hyE : y ∈ E := hxyE (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  rcases hH.2.2.2 C hC E hE with hCE | hEC | hdisj
  · exact hCE hz
  · rcases eq_or_ne E C with rfl | hne
    · exact hz
    have hEsC : E ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hEC, hne⟩
    rcases hH.2.2.2 D hDH E hE with hDE | hED | hdisj'
    · have hcard := hmax E (Finset.mem_filter.mpr ⟨hE, hxE, hEsC⟩)
      exact absurd ((Finset.eq_of_subset_of_card_le hDE hcard) ▸ hyE) hyD
    · exact absurd (hED hyE) hyD
    · exact absurd hxE (Finset.disjoint_left.mp hdisj' hxD)
  · exact absurd hxE (Finset.disjoint_left.mp hdisj hx)

/-- **Vertex labels that explain a symbolic map agree on inner vertices.** If a rooted phylogenetic
tree on the genes, given by its hierarchy of clusters $H$, explains a map $\delta$ with the vertex
labelings $t$ and $t'$, then $t$ and $t'$ agree on every inner vertex, that is, on every cluster
with at least two genes.

Source: [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology
and Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1, 2021, Section 2.2, Lemma 2,
the last sentence of its proof) (not read; unverified)][hellmuth2021combining]. -/
theorem ExplainsSymbols.eq_of_two_le_card {H : Finset (Finset α)} (hH : IsHierarchy Finset.univ H)
    {t t' : Finset α → M} {δ : α → α → M} (h : ExplainsSymbols H t δ)
    (h' : ExplainsSymbols H t' δ) {C : Finset α} (hC : C ∈ H) (h2 : 2 ≤ C.card) : t C = t' C := by
  obtain ⟨x, y, hxy, rfl⟩ := exists_lcaCluster_eq hH hC h2
  rw [h x y hxy, h' x y hxy]

/-- **Compatible explanations give a tree-like pair.** If a family $H_1$ of sets of genes explains
a map $\delta$ to labels with some vertex labeling, a family $H_2$ explains a map $\varepsilon$ to
finite sets of colours with some edge labeling, and $H_1 \cup H_2$ is a hierarchy on the genes, then
$\delta$ and $\varepsilon$ form a tree-like pair.

Source: derived here, by the argument of the converse direction of the proof of Theorem 1 in [M.
Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology and
Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1, 2021, Section 3)
(not read; unverified)][hellmuth2021combining], which takes for $H_1$ and $H_2$ the least-resolved
trees. -/
theorem isTreeLike_of_isHierarchy_union {H₁ H₂ : Finset (Finset α)} {t : Finset α → M}
    {l : Finset α → Finset N} {δ : α → α → M} {ε : α → α → Finset N} (hδ : ExplainsSymbols H₁ t δ)
    (hε : ExplainsTransfers H₂ l ε) (hH : IsHierarchy Finset.univ (H₁ ∪ H₂)) : IsTreeLike δ ε :=
  ⟨H₁ ∪ H₂, symbolExtension H₁ t, fitchExtension H₂ l, hH,
    explainsSymbols_symbolExtension Finset.subset_union_left hδ,
    explainsTransfers_fitchExtension Finset.subset_union_right hε⟩

namespace Cost

/-- **Input layout of the cost model.** For $n$ genes, $c$ colours, a map $\delta$ from pairs of
genes to natural-number labels and a map $\varepsilon$ from pairs of genes to sets of colours, the
initial memory of the unit-cost real RAM: word $0$ holds $n$, word $1$ holds $c$, word
$2 + n x + y$ holds $\delta(x, y)$, word $2 + n^2 + (n x + y) c + k$ holds $1$ if
$k \in \varepsilon(x, y)$ and $0$ otherwise, and every other word holds $0$.

Source: introduced here, to state [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F.
Stadler, *Combining Orthology and Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1,
2021, Section 3, Theorem 2) (not read; unverified)][hellmuth2021combining] in the cost model
`Cslib.Computability.RealExpRAM`. -/
noncomputable def input {n c : ℕ} (δ : Fin n → Fin n → ℕ) (ε : Fin n → Fin n → Finset (Fin c)) :
    ℕ → ℝ :=
  fun a => if a = 0 then (n : ℝ) else if a = 1 then (c : ℝ) else
    ∑ x : Fin n, ∑ y : Fin n, ((if a = 2 + n * x + y then (δ x y : ℝ) else 0) +
      ∑ k : Fin c, if a = 2 + n * n + (n * x + y) * c + k ∧ k ∈ ε x y then 1 else 0)

-- Unfolds `input`.
theorem input_def {n c : ℕ} (δ : Fin n → Fin n → ℕ) (ε : Fin n → Fin n → Finset (Fin c)) (a : ℕ) :
    input δ ε a = if a = 0 then (n : ℝ) else if a = 1 then (c : ℝ) else
      ∑ x : Fin n, ∑ y : Fin n, ((if a = 2 + n * x + y then (δ x y : ℝ) else 0) +
        ∑ k : Fin c, if a = 2 + n * n + (n * x + y) * c + k ∧ k ∈ ε x y then 1 else 0) := by
  unfold input
  rfl

/-- **Correct output of the cost model.** For $n$ genes, $c$ colours and maps $\delta$ and
$\varepsilon$ as in `input`, a final memory of the unit-cost real RAM is correct if word $0$ is $1$
when $(\delta, \varepsilon)$ is tree-like and $0$ otherwise and, when it is tree-like, the memory
lists the clusters $C_0, \dots, C_{m-1}$ of a least-resolved tree explaining both maps, with a
labeling $t$ of its vertices and a labeling $l$ of its edges: word $1$ holds $m$ and, for each
$j < m$, the block of words starting at $2 + j (n + c + 1)$ holds, for each gene $x$, the value $1$
exactly when $x \in C_j$, then $t(C_j)$, then, for each colour $k$, the value $1$ exactly when
$k \in l(C_j)$. The label word of a cluster with a single gene may hold any natural number, and the
colour words of the cluster of all genes are left free.

Source: introduced here, to state [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F.
Stadler, *Combining Orthology and Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1,
2021, Section 3, Theorem 2) (not read; unverified)][hellmuth2021combining] in the cost model
`Cslib.Computability.RealExpRAM`. -/
def Outputs {n c : ℕ} (δ : Fin n → Fin n → ℕ) (ε : Fin n → Fin n → Finset (Fin c))
    (mem : ℕ → ℝ) : Prop :=
  (mem 0 = 0 ∨ mem 0 = 1) ∧ (mem 0 = 1 ↔ IsTreeLike δ ε) ∧
    (IsTreeLike δ ε → ∃ (H : Finset (Finset (Fin n))) (t : Finset (Fin n) → ℕ)
      (l : Finset (Fin n) → Finset (Fin c)), IsLeastResolvedPair H t l δ ε ∧
      ∃ (m : ℕ) (f : Fin m → Finset (Fin n)), mem 1 = m ∧ Function.Injective f ∧
        Finset.univ.image f = H ∧ ∀ j : Fin m,
          (∀ x : Fin n, x ∈ f j ↔ mem (2 + j * (n + c + 1) + x) = 1) ∧
          mem (2 + j * (n + c + 1) + n) = t (f j) ∧
          ∀ k : Fin c, k ∈ l (f j) ↔ mem (2 + j * (n + c + 1) + n + 1 + k) = 1)

-- Unfolds `Outputs`.
theorem outputs_iff {n c : ℕ} {δ : Fin n → Fin n → ℕ} {ε : Fin n → Fin n → Finset (Fin c)}
    {mem : ℕ → ℝ} :
    Outputs δ ε mem ↔ (mem 0 = 0 ∨ mem 0 = 1) ∧ (mem 0 = 1 ↔ IsTreeLike δ ε) ∧
      (IsTreeLike δ ε → ∃ (H : Finset (Finset (Fin n))) (t : Finset (Fin n) → ℕ)
        (l : Finset (Fin n) → Finset (Fin c)), IsLeastResolvedPair H t l δ ε ∧
        ∃ (m : ℕ) (f : Fin m → Finset (Fin n)), mem 1 = m ∧ Function.Injective f ∧
          Finset.univ.image f = H ∧ ∀ j : Fin m,
            (∀ x : Fin n, x ∈ f j ↔ mem (2 + j * (n + c + 1) + x) = 1) ∧
            mem (2 + j * (n + c + 1) + n) = t (f j) ∧
            ∀ k : Fin c, k ∈ l (f j) ↔ mem (2 + j * (n + c + 1) + n + 1 + k) = 1) :=
  Iff.rfl

end Cost

end Domains.Biology.Phylogenetics.OrthologyXenologyCommonTrees
