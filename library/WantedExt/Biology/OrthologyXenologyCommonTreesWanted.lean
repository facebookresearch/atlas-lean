/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.RealExpRAM
public import Domains.Biology.Phylogenetics.OrthologyXenologyCommonTrees

/-!
# Tree-like pairs of symbolic ultrametrics and Fitch maps

A symbolic map, such as an orthology relation, is explained exactly by the refinements of its
least-resolved tree, with unique vertex labels; a Fitch map, such as a xenology relation, likewise,
with a unique labeling of least total size; and the two are explained by a common tree exactly when
the clusters of their least-resolved trees together form a hierarchy, in which case the common
least-resolved tree is unique and inherits its labels. Constraints (C) and (C1) on the labels hold
for some common explanation exactly when they hold for that least-resolved tree. Whether two maps
form a tree-like pair can be decided, and their least-resolved tree built, in
$O(|L|^2 (|N| + 1))$ steps for $|L|$ genes and $|N|$ colours. This module states that target for
the definitions of `Domains.Biology.Phylogenetics.OrthologyXenologyCommonTrees`.

## Main results

* `WantedExt.Biology.OrthologyXenologyCommonTreesWanted.orthologyXenologyCommonTrees`: the target
  statement on trees and labels.
* `WantedExt.Biology.OrthologyXenologyCommonTreesWanted.treeLike_unit_cost`: the decision and
  construction algorithm and its running time, in the unit-cost real RAM
  `Cslib.Computability.RealExpRAM`.

The module `Domains.Biology.Phylogenetics.OrthologyXenologyCommonTrees` proves the fourth item of
the first target statement as `ExplainsSymbols.eq_of_two_le_card`.

## References

* [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology and
  Xenology Data in a Common Phylogenetic Tree*, arXiv:2107.01893v1 (2021)
  (not read; unverified)][hellmuth2021combining]
-/

public section

namespace WantedExt.Biology.OrthologyXenologyCommonTreesWanted

open Cslib.Bioinformatics.Phylogenetics.Splits
open Cslib.Computability
open Domains.Biology.Phylogenetics.OrthologyXenologyCommonTrees
open Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories (children)

/-- **Tree-like pairs of symbolic ultrametrics and Fitch maps.** Let the genes form a nonempty
finite set (a hierarchy contains the set of all genes, and its members are nonempty), let $\delta$
map ordered pairs of distinct genes to labels and $\varepsilon$ map them to finite sets of colours.
A rooted phylogenetic tree on the genes is given by its hierarchy of clusters; it explains $\delta$
with a labeling $t$ of its inner vertices if $t$ sends the last common ancestor of any two distinct
genes $x$ and $y$ to $\delta(x, y)$, and it explains $\varepsilon$ with a labeling $\lambda$ of its
edges if, for all distinct genes $x$ and $y$, the colours of $\varepsilon(x, y)$ are those found on
the edges of the path from the last common ancestor of $x$ and $y$ down to $y$. A tree is least
resolved for $\delta$ if it explains $\delta$ and no other tree that it refines does; an
edge-labeled tree is least resolved for $\varepsilon$, or for both maps, if it explains them and no
other edge-labeled tree that it refines does with at most the colours of each of its edges on the
corresponding edge.

1. $\delta$ is explained by some tree if and only if it is a symbolic ultrametric.
2. If $\delta$ is a symbolic ultrametric, it has a least-resolved tree, and any two of its
   least-resolved trees have the same clusters.
3. If $H_\delta$ is the hierarchy of a least-resolved tree for $\delta$, a tree with hierarchy $H$
   explains $\delta$ with some vertex labeling if and only if $H_\delta \subseteq H$, that is, the
   tree refines the least-resolved tree; and every vertex labeling with which the least-resolved
   tree explains $\delta$ is discriminating: an inner vertex and each of its inner children carry
   distinct labels.
4. Two vertex labelings with which the same tree explains $\delta$ agree on every inner vertex.
5. If $\varepsilon$ is a Fitch map, it has a least-resolved tree, and any two of its least-resolved
   trees have the same clusters and the same labels on their edges.
6. If $(H_\varepsilon, \lambda_\varepsilon)$ is a least-resolved tree for $\varepsilon$, every
   edge-labeled tree that explains $\varepsilon$ refines it.
7. If $(H_\varepsilon, \lambda_\varepsilon)$ is a least-resolved tree for $\varepsilon$, a tree with
   hierarchy $H$ explains $\varepsilon$ with some edge labeling if and only if
   $H_\varepsilon \subseteq H$.
8. If $(H_\varepsilon, \lambda_\varepsilon)$ is a least-resolved tree for $\varepsilon$ and a tree
   with hierarchy $H$ explains $\varepsilon$ with an edge labeling $\lambda$, then it explains
   $\varepsilon$ with the labeling that keeps $\lambda_\varepsilon$ on the clusters of
   $H_\varepsilon$ and is empty elsewhere, whose total label size $\sum_e |\lambda(e)|$ is at most
   that of $\lambda$, with equality only when $\lambda$ is that labeling on every edge.
9. $\delta$ and $\varepsilon$ form a tree-like pair if and only if $\delta$ is a symbolic
   ultrametric, $\varepsilon$ is a Fitch map, and the union of the hierarchies of any
   least-resolved trees for $\delta$ and for $\varepsilon$ is a hierarchy.
10. If $\delta$ and $\varepsilon$ form a tree-like pair, and $H_\delta$ with vertex labeling
    $t_\delta$ and $(H_\varepsilon, \lambda_\varepsilon)$ are least-resolved trees for them, then
    the tree with hierarchy $H_\delta \cup H_\varepsilon$, the vertex labels inherited from
    $t_\delta$ and the edge labels inherited from $\lambda_\varepsilon$ is least resolved for both
    maps, and every least-resolved tree for both maps has these clusters and these labels on its
    inner vertices and edges.
11. For every set $M_0$ of vertex labels, $\delta$ and $\varepsilon$ form an $M_0$-tree-like pair if
    and only if they form a tree-like pair and every least-resolved tree for both maps satisfies
    conditions (C) and (C1).

Source: [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology
and Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1, 2021; items 1 and 2, and the
discriminating labeling of item 3: Section 2.2, the paragraph after Definition 1, crediting its
references 2 and 9 (not read; unverified); items 3 and 4: Lemma 2; items 5 and 6: Section 2.3 and
Proposition 1, crediting its reference 12 (not read; unverified); item 7: Lemma 3; item 8:
Proposition 1, Lemma 3 and Corollary 2; items 9 and 10: Section 3, Theorem 1; item 11: Section 4,
Theorem 3) (not read; unverified)][hellmuth2021combining], which takes the sets of labels and of
colours finite. -/
public theorem_wanted orthologyXenologyCommonTrees {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] {M N : Type*} (δ : α → α → M) (ε : α → α → Finset N) :
    ((∃ H t, IsHierarchy Finset.univ H ∧ ExplainsSymbols H t δ) ↔ IsSymbolicUltrametric δ) ∧
    (IsSymbolicUltrametric δ → (∃ H, IsLeastResolvedSymbolic H δ) ∧
      ∀ H H', IsLeastResolvedSymbolic H δ → IsLeastResolvedSymbolic H' δ → H = H') ∧
    (∀ Hδ, IsLeastResolvedSymbolic Hδ δ →
      (∀ H, IsHierarchy Finset.univ H → ((∃ t : Finset α → M, ExplainsSymbols H t δ) ↔ Hδ ⊆ H)) ∧
      ∀ tδ, ExplainsSymbols Hδ tδ δ → ∀ C ∈ Hδ, ∀ D ∈ children Hδ C, 2 ≤ D.card → tδ D ≠ tδ C) ∧
    (∀ H, IsHierarchy Finset.univ H → ∀ t t', ExplainsSymbols H t δ → ExplainsSymbols H t' δ →
      ∀ C ∈ H, 2 ≤ C.card → t C = t' C) ∧
    (IsFitchMap ε → (∃ Hε lε, IsLeastResolvedFitch Hε lε ε) ∧
      ∀ H l H' l', IsLeastResolvedFitch H l ε → IsLeastResolvedFitch H' l' ε →
        H = H' ∧ ∀ C ∈ H, C ≠ Finset.univ → l C = l' C) ∧
    (∀ Hε lε, IsLeastResolvedFitch Hε lε ε → ∀ H l, IsHierarchy Finset.univ H →
      ExplainsTransfers H l ε → LabelRefines Hε lε H l) ∧
    (∀ Hε lε, IsLeastResolvedFitch Hε lε ε → ∀ H, IsHierarchy Finset.univ H →
      ((∃ l : Finset α → Finset N, ExplainsTransfers H l ε) ↔ Hε ⊆ H)) ∧
    (∀ Hε lε, IsLeastResolvedFitch Hε lε ε → ∀ H l, IsHierarchy Finset.univ H →
      ExplainsTransfers H l ε →
        ExplainsTransfers H (fitchExtension Hε lε) ε ∧
          labelWeight H (fitchExtension Hε lε) ≤ labelWeight H l ∧
          (labelWeight H l = labelWeight H (fitchExtension Hε lε) →
            ∀ C ∈ H, C ≠ Finset.univ → l C = fitchExtension Hε lε C)) ∧
    (IsTreeLike δ ε ↔ IsSymbolicUltrametric δ ∧ IsFitchMap ε ∧
      ∀ Hδ Hε lε, IsLeastResolvedSymbolic Hδ δ → IsLeastResolvedFitch Hε lε ε →
        IsHierarchy Finset.univ (Hδ ∪ Hε)) ∧
    (∀ Hδ tδ Hε lε, IsLeastResolvedSymbolic Hδ δ → ExplainsSymbols Hδ tδ δ →
      IsLeastResolvedFitch Hε lε ε → IsTreeLike δ ε →
        IsLeastResolvedPair (Hδ ∪ Hε) (symbolExtension Hδ tδ) (fitchExtension Hε lε) δ ε ∧
          ∀ H t l, IsLeastResolvedPair H t l δ ε → H = Hδ ∪ Hε ∧
            (∀ C ∈ H, 2 ≤ C.card → t C = symbolExtension Hδ tδ C) ∧
            ∀ C ∈ H, C ≠ Finset.univ → l C = fitchExtension Hε lε C) ∧
    ∀ M₀ : Set M, IsConstrainedTreeLike M₀ δ ε ↔
      IsTreeLike δ ε ∧
        ∀ H t l, IsLeastResolvedPair H t l δ ε → SatisfiesC H l ∧ SatisfiesC1 H t l M₀

/-- **Deciding tree-likeness and building the least-resolved tree in $O(|L|^2 (|N| + 1))$
steps.** There are a single program of the unit-cost real RAM `Cslib.Computability.RealExpRAM` and
a constant $C$ such that, for a set $L$ of $n \ge 1$ genes (with no genes no pair is tree-like and
the input memory already meets the output specification, so that case is left out), a set $N$ of
$c$ colours, a map $\delta$ from ordered pairs of genes to labels given as natural numbers and a map
$\varepsilon$ from ordered pairs of genes to sets of colours, written in the memory layout
`Cost.input`, the program halts within $C (n^2 (c + 1) + 1)$ steps, a bound that stays positive
when there are no colours,
with a memory that says whether $\delta$ and $\varepsilon$ form a tree-like pair and, if they do,
lists a least-resolved tree for both maps with its clusters, its vertex labels and its edge labels
(`Cost.Outputs`). Each instruction, including real arithmetic, comparison and indexed memory
access, costs one step; this is not a bound on bit complexity.

Source: [M. Hellmuth, M. Michel, N. N. Nøjgaard, D. Schaller and P. F. Stadler, *Combining Orthology
and Xenology Data in a Common Phylogenetic Tree* (arXiv:2107.01893v1, 2021, Section 3, Theorem 2)
(not read; unverified)][hellmuth2021combining], which states the bound $O(|L|^2 |N|)$ for $|L|$
genes and $|N|$ colours. -/
public theorem_wanted treeLike_unit_cost :
    ∃ (code : List RealExpRAM.Instruction) (C : ℕ), ∀ (n c : ℕ), 1 ≤ n →
      ∀ (δ : Fin n → Fin n → ℕ) (ε : Fin n → Fin n → Finset (Fin c)), ∃ mem,
        RealExpRAM.run code (C * (n ^ 2 * (c + 1) + 1)) 0 (Cost.input δ ε) = some mem ∧
          Cost.Outputs δ ε mem

end WantedExt.Biology.OrthologyXenologyCommonTreesWanted
