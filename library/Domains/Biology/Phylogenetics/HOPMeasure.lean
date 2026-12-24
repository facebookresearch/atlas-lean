/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.LongestCommonSubsequence
public import Domains.Biology.Phylogenetics.OLAMeasureBoundDefs
public import Domains.Biology.Phylogenetics.Phylo2VecDefs
public import Domains.Biology.Phylogenetics.RobinsonFouldsLCA
public import Domains.Biology.Phylogenetics.TreeChildHybridizationDefs
public import Mathlib.InformationTheory.Hamming
public import MathlibExt.Combinatorics.Enumerative.CollessIndex
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# HOP and P2V measures, hybrid numbers and acyclic agreement forests

For an ordering $\sigma$ of the taxa, the HOP construction labels the vertices of a rooted binary
phylogenetic tree and cuts it into paths, one ending at each leaf; the labels met along each path
form a block. The HOP distance of two trees under $\sigma$ counts the block labels left outside
longest common subsequences of corresponding blocks, and the HOP measure is the least HOP
distance over all orderings. This module defines the HOP and Phylo2Vec (P2V) distances and
measures, rooted binary phylogenetic networks and the hybrid number of two trees, acyclic
agreement forests, and the decision problems HOP MEASURE and HYBRID NUMBER. It proves that the
HOP distance and the HOP measure are symmetric, that the HOP measure is not a metric, and that the
reticulation number of a binary network is its number of vertices of in-degree $2$. The statements
of `WantedExt.Biology.HOPMeasureWanted` are about these definitions.

## Implementation notes

* Trees are planar trees `PlaneTree (Fin n)`, as in `WantedExt.Biology.OLAMeasureBoundWanted`, whose
  leaves are the taxa `Fin n`, each exactly once; the root `ρ` of out-degree one is implicit, and
  two trees are the same phylogenetic tree when they have the same clusters.
* An ordering is a permutation `σ` of `Fin n`, and the rank of a taxon `x` is `σ x`, counted from
  `0` where the source counts from `1`. Every label below is one less than the source's: an
  injective relabelling, which changes no comparison of labels, no longest common subsequence
  length and no Hamming distance.
* In a tree whose leaves are distinct taxa, a vertex is identified by its cluster, the set of taxa
  below it, which determines it.
* Phylogenetic networks are the network codes `Network` of
  `WantedExt.Biology.TreeChildHybridizationWanted` (defined in
  `Domains.Biology.Phylogenetics.TreeChildHybridizationDefs`), and a network displays a tree as
  in its `Displays`. The reticulation number `hybridization` of a network is the sum over its
  vertices of their in-degree minus one, truncated at $0$; for a rooted binary phylogenetic
  network (`IsBinaryNetwork`) it is the number of vertices of in-degree $2$
  (`hybridization_eq_length_filter`). The networks that
  `WantedExt.Biology.TreeChildHybridizationWanted.IsNetwork` describes have a root of out-degree
  $2$, except the network on one taxon, a single vertex of out-degree $0$ that carries the taxon,
  and reticulations of in-degree at least $2$. `IsBinaryNetwork` here follows the source, with a
  root of out-degree $1$ and reticulations of in-degree exactly $2$.
* Acyclic agreement forests are given by sets of taxa of planar trees.
  `WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted` describes agreement
  forests on $\rho$-augmented unrooted trees, and `Phylogenetics.AgreementForest` (in
  `Domains.Biology.Phylogenetics.AcyclicAgreementForestApprox`) forests of trees with named
  vertices.
* The decision problems read a tree from its preorder code
  `WantedExt.Biology.TreeChildHybridizationWanted.encodeTree`.

## References

* [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
  phylogenetic trees*][linz2025order]
-/

public section

namespace Domains.Biology.Phylogenetics.HOPMeasure

open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)
open WantedExt.Biology.OLAMeasureBoundWanted
  (taxa clusters restrict siblingSubtree prefixTaxa minRank)
open WantedExt.Biology.TreeChildHybridizationWanted
  (Network Arc indegree outdegree Displays encodeTree hybridization)
open WantedExt.Biology.Phylo2VecWanted (highestCherry)
open Domains.Biology.Phylogenetics.RobinsonFouldsLCA (lcaCluster)

variable {n : ℕ}

-- `minRank T σ` as a recursion on the tree, which `decide` can evaluate: `minRank` sorts a finite
-- set.
private def leastRank (σ : Equiv.Perm (Fin n)) : PlaneTree (Fin n) → ℕ
  | .leaf x => (σ x).val
  | .node l r => min (leastRank σ l) (leastRank σ r)

private theorem leastRank_eq_minRank (σ : Equiv.Perm (Fin n)) :
    ∀ T : PlaneTree (Fin n), leastRank σ T = minRank T σ
  | .leaf x => by simp [leastRank, minRank, taxa]
  | .node l r => by
    have hne : ∀ T : PlaneTree (Fin n), ((taxa T).image fun x => (σ x).val).Nonempty := by
      intro T
      induction T with
      | leaf x => simp [taxa]
      | node l r ih _ => exact ih.mono (by simp [taxa, Finset.image_union])
    have hmin : ∀ T : PlaneTree (Fin n),
        minRank T σ = ((taxa T).image fun x => (σ x).val).min' (hne T) := by
      intro T
      rw [Finset.min'_eq_sorted_zero]
      simp only [minRank]
      rw [List.getElem?_eq_getElem (by simpa [Finset.length_sort] using Finset.card_pos.2 (hne T)),
        Option.getD_some]
    rw [leastRank, leastRank_eq_minRank σ l, leastRank_eq_minRank σ r, hmin, hmin, hmin]
    simp only [taxa, Finset.image_union]
    apply le_antisymm
    · refine Finset.le_min' _ _ _ fun y hy => ?_
      rcases Finset.mem_union.1 hy with hy | hy
      · exact (min_le_left _ _).trans (Finset.min'_le _ _ hy)
      · exact (min_le_right _ _).trans (Finset.min'_le _ _ hy)
    · exact le_min (Finset.min'_subset _ Finset.subset_union_left)
        (Finset.min'_subset _ Finset.subset_union_right)

/-- **HOP labels.** Let $\sigma$ be an ordering of the taxa and $m(v)$ the least rank $\sigma(x)$
of a taxon $x$ below a vertex $v$ (`minRank`). The HOP label of a leaf $x$ is its rank
$\sigma(x)$, and the HOP label of a vertex other than the root with children $v_1$ and $v_2$ is
$\max\{m(v_1), m(v_2)\}$; the root $\rho$, not represented in the planar tree, has label $0$.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 2.3, p. 5, and Algorithm 3, lines 3–13, p. 6)][linz2025order], whose
ranks and labels start at $1$. -/
def hopLabel (σ : Equiv.Perm (Fin n)) : PlaneTree (Fin n) → ℕ
  | .leaf x => (σ x).val
  | .node l r => max (minRank l σ) (minRank r σ)

-- The HOP label of a leaf.
theorem hopLabel_leaf (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    hopLabel σ (.leaf x) = (σ x).val := by
  rw [hopLabel]

-- The HOP label of a vertex other than a leaf.
theorem hopLabel_node (σ : Equiv.Perm (Fin n)) (l r : PlaneTree (Fin n)) :
    hopLabel σ (.node l r) = max (minRank l σ) (minRank r σ) := by
  rw [hopLabel]

-- `hopLabel` with the least ranks computed by `leastRank`, for `decide`.
private def hopLabelEval (σ : Equiv.Perm (Fin n)) : PlaneTree (Fin n) → ℕ
  | .leaf x => (σ x).val
  | .node l r => max (leastRank σ l) (leastRank σ r)

private theorem hopLabel_eq_eval : @hopLabel n = @hopLabelEval n := by
  funext σ T
  cases T with
  | leaf x => rfl
  | node l r => simp only [hopLabel, hopLabelEval, leastRank_eq_minRank]

/-- **The path to a leaf.** The vertices other than the leaf on the path from the top vertex of a
planar tree down to the leaf $x$, from the top down, each given by the subtree rooted at it. When
several leaves carry $x$, the path goes to the leftmost one; when $x$ is not a leaf of the tree,
the path follows right children down to a leaf.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 2.3, Algorithm 3, line 16, p. 6)][linz2025order]. -/
def pathToLeaf (x : Fin n) : PlaneTree (Fin n) → List (PlaneTree (Fin n))
  | .leaf _ => []
  | .node l r => .node l r :: if x ∈ l.leaves then pathToLeaf x l else pathToLeaf x r

-- The path from a leaf.
theorem pathToLeaf_leaf (x y : Fin n) : pathToLeaf x (.leaf y) = [] := by
  rw [pathToLeaf]

-- The path from a vertex other than a leaf.
theorem pathToLeaf_node (x : Fin n) (l r : PlaneTree (Fin n)) :
    pathToLeaf x (.node l r) =
      .node l r :: if x ∈ l.leaves then pathToLeaf x l else pathToLeaf x r := by
  rw [pathToLeaf]

/-- **HOP blocks.** Let $\sigma$ be an ordering of the taxa and $x_i$ the taxon of rank $i$. The
block $\mathbf v_i$ of a tree $T$ lists, from the top down, the HOP labels of the vertices of the
path `pathToLeaf` from the top vertex of $T$ to the leaf $x_i$ that lie below every vertex of that
path with HOP label $i$: going up from $x_i$, the vertices met before the first vertex with label
$i$, or all of them when there is none. For a tree whose leaves are the taxa, each once, these are
the interior vertices of the path $P_i$ from the vertex other than a leaf with HOP label $i$ to the
leaf $x_i$, where for $i = 0$ that vertex is the root $\rho$.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 2.3, Algorithm 3, lines 14–18, p. 6)][linz2025order], which writes
$\mathbf v_i$ or $v(P_i)$ and counts ranks and labels from $1$. -/
def hopBlock (σ : Equiv.Perm (Fin n)) (T : PlaneTree (Fin n)) (i : Fin n) : List ℕ :=
  (((pathToLeaf (σ.symm i) T).reverse.takeWhile fun u => hopLabel σ u != i.val).reverse).map
    (hopLabel σ)

-- The defining formula of the HOP blocks.
theorem hopBlock_def (σ : Equiv.Perm (Fin n)) (T : PlaneTree (Fin n)) (i : Fin n) :
    hopBlock σ T i =
      (((pathToLeaf (σ.symm i) T).reverse.takeWhile fun u => hopLabel σ u != i.val).reverse).map
        (hopLabel σ) := by
  rw [hopBlock]

/-- **The HOP vector.** For an ordering $\sigma$ of the taxa, the HOP vector of a tree $T$ is
$[0, \mathbf v_0, \underline 0, \mathbf v_1, \underline 1, \dots, \mathbf v_{n-1},
\underline{n - 1}]$: the label $0$ of the root, then for each rank $i$ the block $\mathbf v_i$
followed by the label $\underline i$ of the leaf of rank $i$. Labels of vertices other than leaves
are written `Sum.inl` and labels of leaves, underlined in the source, `Sum.inr`.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 2.3, Algorithm 3, line 19, p. 6)][linz2025order], whose labels start
at $1$. -/
def hopVector (σ : Equiv.Perm (Fin n)) (T : PlaneTree (Fin n)) : List (ℕ ⊕ ℕ) :=
  .inl 0 :: (List.finRange n).flatMap fun i => (hopBlock σ T i).map .inl ++ [.inr i.val]

-- The defining formula of the HOP vector.
theorem hopVector_def (σ : Equiv.Perm (Fin n)) (T : PlaneTree (Fin n)) :
    hopVector σ T =
      .inl 0 :: (List.finRange n).flatMap fun i => (hopBlock σ T i).map .inl ++ [.inr i.val] := by
  rw [hopVector]

/-- **The HOP distance.** For an ordering $\sigma$ of the taxa and trees $T$ and $T'$ with HOP
blocks $\mathbf u_i$ and $\mathbf v_i$,
$d^\sigma_{\mathrm{HOP}}(T, T') = (n - 1) - \sum_{i=0}^{n-2} |\mathrm{LCS}(\mathbf u_i,
\mathbf v_i)|$, where $|\mathrm{LCS}(\mathbf u, \mathbf v)|$ is the length of a longest common
subsequence, computed by `Cslib.Algorithms.Lean.longestCommonSubsequence`; the subtraction is
truncated at $0$.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 2.4, item 3, pp. 6–7)][linz2025order], whose blocks are numbered from
$1$ to $n - 1$ and whose display of $d^\sigma_{\mathrm{HOP}}$ has the leading term $n$. -/
def hopDist (σ : Equiv.Perm (Fin n)) (T T' : PlaneTree (Fin n)) : ℕ :=
  (n - 1) - ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val + 1 < n),
    (Cslib.Algorithms.Lean.longestCommonSubsequence (hopBlock σ T i) (hopBlock σ T' i)).ret.1

-- The defining formula of the HOP distance.
theorem hopDist_def (σ : Equiv.Perm (Fin n)) (T T' : PlaneTree (Fin n)) :
    hopDist σ T T' =
      (n - 1) - ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val + 1 < n),
        (Cslib.Algorithms.Lean.longestCommonSubsequence (hopBlock σ T i)
          (hopBlock σ T' i)).ret.1 := by
  rw [hopDist]

-- `hopBlock` and `hopDist` with the HOP labels computed by `hopLabelEval`, for `decide`.
private def hopBlockEval (σ : Equiv.Perm (Fin n)) (T : PlaneTree (Fin n)) (i : Fin n) : List ℕ :=
  (((pathToLeaf (σ.symm i) T).reverse.takeWhile fun u => hopLabelEval σ u != i.val).reverse).map
    (hopLabelEval σ)

private def hopDistEval (σ : Equiv.Perm (Fin n)) (T T' : PlaneTree (Fin n)) : ℕ :=
  (n - 1) - ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val + 1 < n),
    (Cslib.Algorithms.Lean.longestCommonSubsequence (hopBlockEval σ T i)
      (hopBlockEval σ T' i)).ret.1

private theorem hopBlock_eq_eval : @hopBlock n = @hopBlockEval n := by
  funext σ T i
  simp only [hopBlock, hopBlockEval, hopLabel_eq_eval]

private theorem hopDist_eq_eval : @hopDist n = @hopDistEval n := by
  funext σ T T'
  simp only [hopDist, hopDistEval, hopBlock_eq_eval]

-- Follows the form of `olaMeasure` in `WantedExt.Biology.OLAMeasureBoundWanted`.
/-- **The HOP measure.** $d^*_{\mathrm{HOP}}(T, T')$ is the least HOP distance
$d^\sigma_{\mathrm{HOP}}(T, T')$ over all orderings $\sigma$ of the taxa.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 2.4, p. 7)][linz2025order]. -/
def hopMeasure (T T' : PlaneTree (Fin n)) : ℕ :=
  (Finset.univ.image fun σ : Equiv.Perm (Fin n) => hopDist σ T T').min'
    (Finset.image_nonempty.mpr (@Finset.univ_nonempty _ inferInstance ⟨1⟩))

-- The defining formula of the HOP measure.
theorem hopMeasure_def (T T' : PlaneTree (Fin n)) :
    hopMeasure T T' =
      (Finset.univ.image fun σ : Equiv.Perm (Fin n) => hopDist σ T T').min'
        (Finset.image_nonempty.mpr (@Finset.univ_nonempty _ inferInstance ⟨1⟩)) := by
  rw [hopMeasure]

-- Adapted from `collapseCherry` in `WantedExt.Biology.Phylo2VecWanted`, which gives the lower
-- label instead.
/-- **Giving a vertex a P2V label.** In a planar tree whose leaves carry a label and a cluster,
replace each vertex whose two children are leaves and whose cluster, the sum of the clusters of
its children, is $C$ by a leaf carrying the label $j$ and the cluster $C$.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 2.2, Algorithm 2, lines 12–13, p. 5)][linz2025order]. -/
def labelVertex (C : Multiset ℕ) (j : ℕ) :
    PlaneTree (ℕ × Multiset ℕ) → PlaneTree (ℕ × Multiset ℕ)
  | .leaf a => .leaf a
  | .node (.leaf a) (.leaf b) =>
    if a.2 + b.2 = C then .leaf (j, C) else .node (.leaf a) (.leaf b)
  | .node l r => .node (labelVertex C j l) (labelVertex C j r)

-- Labelling at a leaf.
theorem labelVertex_leaf (C : Multiset ℕ) (j : ℕ) (a : ℕ × Multiset ℕ) :
    labelVertex C j (.leaf a) = .leaf a := by
  rw [labelVertex]

-- Labelling at a vertex whose two children are leaves.
theorem labelVertex_node_leaf_leaf (C : Multiset ℕ) (j : ℕ) (a b : ℕ × Multiset ℕ) :
    labelVertex C j (.node (.leaf a) (.leaf b)) =
      if a.2 + b.2 = C then .leaf (j, C) else .node (.leaf a) (.leaf b) := by
  rw [labelVertex]

-- Labelling at a vertex with a child that is not a leaf.
theorem labelVertex_node (C : Multiset ℕ) (j : ℕ) (l r : PlaneTree (ℕ × Multiset ℕ))
    (h : ¬ ((∃ a, l = .leaf a) ∧ ∃ b, r = .leaf b)) :
    labelVertex C j (.node l r) = .node (labelVertex C j l) (labelVertex C j r) := by
  rcases l with a | ⟨l₁, l₂⟩ <;> rcases r with b | ⟨r₁, r₂⟩
  · exact absurd ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ h
  all_goals simp [labelVertex]

-- Follows the form of `pruningClusters` in `WantedExt.Biology.Phylo2VecWanted`.
/-- **P2V labels of the vertices of a tree.** Starting from a planar tree whose leaves carry their
labels and clusters, at most $k$ times: among the vertices whose two children carry labels, take
the one with the highest labelled child (`highestCherry`), give it the next label $j$,
$j + 1, \dots$, and record its cluster with that label.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 2.2, Algorithm 2, lines 11–14, p. 5)][linz2025order]. -/
def p2vLabels : ℕ → ℕ → PlaneTree (ℕ × Multiset ℕ) → List (Multiset ℕ × ℕ)
  | 0, _, _ => []
  | k + 1, j, t =>
    match highestCherry t with
    | none => []
    | some c => (c.2, j) :: p2vLabels k (j + 1) (labelVertex c.2 j t)

-- No labels in zero steps.
theorem p2vLabels_zero (j : ℕ) (t : PlaneTree (ℕ × Multiset ℕ)) : p2vLabels 0 j t = [] := by
  rw [p2vLabels]

-- The labels in one more step.
theorem p2vLabels_succ (k j : ℕ) (t : PlaneTree (ℕ × Multiset ℕ)) :
    p2vLabels (k + 1) j t =
      match highestCherry t with
      | none => []
      | some c => (c.2, j) :: p2vLabels k (j + 1) (labelVertex c.2 j t) := by
  rw [p2vLabels]
  rfl

-- Follows the form of `olaVector` in `WantedExt.Biology.OLAMeasureBoundWanted`.
/-- **The P2V vector.** Let $\sigma$ be an ordering of the taxa and $x_j$ the taxon of rank $j$.
Coordinate $0$ of the P2V vector of $T$ is $0$ and coordinate $1$ is $1$. For $j \ge 2$, let
$T_j = T|\{\rho, x_0, \dots, x_j\}$, label its leaves by their ranks and its vertices other than
the leaves and $\rho$, one by one, with $j + 1, \dots, 2j$, each time choosing among the vertices
without a label whose two children carry labels the one with the highest labelled child; $\rho$
gets no label. For a tree whose leaves are the taxa, each once, coordinate $j$ is the label of the
sibling of $x_j$ in $T_j$; for other trees it is what the same computation gives. In the
computation each leaf $x$ carries its rank and its cluster $\{x\}$ (`PlaneTree.relabel`).

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 2.2, Algorithm 2, p. 5)][linz2025order], whose ranks start at $1$;
each label here is one less than the source's. -/
def p2vVector (T : PlaneTree (Fin n)) (σ : Equiv.Perm (Fin n)) : Fin n → ℤ :=
  fun j =>
    if j.val = 0 then 0
    else if j.val = 1 then 1
    else
      match restrict T (prefixTaxa σ j) with
      | none => 0
      | some R =>
        match siblingSubtree R (σ.symm j) with
        | .leaf x => ((σ x).val : ℤ)
        | s => (((p2vLabels j.val (j.val + 1)
            (R.relabel fun x => ((σ x).val, ({x.val} : Multiset ℕ)))).lookup
            ((taxa s).val.map Fin.val)).getD 0 : ℤ)

-- The defining formula of the P2V vector.
theorem p2vVector_apply (T : PlaneTree (Fin n)) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    p2vVector T σ j =
      if j.val = 0 then 0
      else if j.val = 1 then 1
      else
        match restrict T (prefixTaxa σ j) with
        | none => 0
        | some R =>
          match siblingSubtree R (σ.symm j) with
          | .leaf x => ((σ x).val : ℤ)
          | s => (((p2vLabels j.val (j.val + 1)
              (R.relabel fun x => ((σ x).val, ({x.val} : Multiset ℕ)))).lookup
              ((taxa s).val.map Fin.val)).getD 0 : ℤ) := by
  rw [p2vVector]
  rfl

/-- **The P2V distance.** $d^\sigma_{\mathrm{P2V}}(T, T')$ is the Hamming distance between the
P2V vectors of $T$ and $T'$ under the ordering $\sigma$.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 2.4, item 2, p. 6)][linz2025order]. -/
def p2vDist (σ : Equiv.Perm (Fin n)) (T T' : PlaneTree (Fin n)) : ℕ :=
  hammingDist (p2vVector T σ) (p2vVector T' σ)

-- The defining formula of the P2V distance.
theorem p2vDist_def (σ : Equiv.Perm (Fin n)) (T T' : PlaneTree (Fin n)) :
    p2vDist σ T T' = hammingDist (p2vVector T σ) (p2vVector T' σ) := by
  rw [p2vDist]

-- Follows the form of `olaMeasure` in `WantedExt.Biology.OLAMeasureBoundWanted`.
/-- **The P2V measure.** $d^*_{\mathrm{P2V}}(T, T')$ is the least P2V distance
$d^\sigma_{\mathrm{P2V}}(T, T')$ over all orderings $\sigma$ of the taxa.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 2.4, p. 7)][linz2025order]. -/
def p2vMeasure (T T' : PlaneTree (Fin n)) : ℕ :=
  (Finset.univ.image fun σ : Equiv.Perm (Fin n) => p2vDist σ T T').min'
    (Finset.image_nonempty.mpr (@Finset.univ_nonempty _ inferInstance ⟨1⟩))

-- The defining formula of the P2V measure.
theorem p2vMeasure_def (T T' : PlaneTree (Fin n)) :
    p2vMeasure T T' =
      (Finset.univ.image fun σ : Equiv.Perm (Fin n) => p2vDist σ T T').min'
        (Finset.image_nonempty.mpr (@Finset.univ_nonempty _ inferInstance ⟨1⟩)) := by
  rw [p2vMeasure]

/-- **Rooted binary phylogenetic networks.** A network code $N$ is a rooted binary phylogenetic
network on the taxa $0, \dots, n - 1$ when its root is one of its vertices (below `N.vertices`),
its arcs join vertices below `N.vertices`, no arc is listed twice and there is no directed cycle;
its root has in-degree $0$ and out-degree $1$; the vertices of out-degree $0$ are exactly the $n$
distinct vertices `N.labels` carrying the taxa, each of in-degree $1$; and every other vertex has
in-degree $1$ and out-degree $2$, or in-degree $2$ and out-degree $1$.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 3, p. 8)][linz2025order]. -/
def IsBinaryNetwork (n : ℕ) (N : Network) : Prop :=
  N.root < N.vertices ∧ N.arcs.Nodup ∧ N.labels.Nodup ∧ N.labels.length = n ∧
    (∀ e ∈ N.arcs, e.1 < N.vertices ∧ e.2 < N.vertices) ∧
    (∀ v < N.vertices, ¬ Relation.TransGen (Arc N) v v) ∧
    indegree N N.root = 0 ∧ outdegree N N.root = 1 ∧
    (∀ v < N.vertices, outdegree N v = 0 ↔ v ∈ N.labels) ∧
    (∀ v ∈ N.labels, v < N.vertices ∧ indegree N v = 1) ∧
    ∀ v < N.vertices, v ≠ N.root → v ∉ N.labels →
      (indegree N v = 1 ∧ outdegree N v = 2) ∨ (indegree N v = 2 ∧ outdegree N v = 1)

-- The defining conditions of a rooted binary phylogenetic network.
theorem isBinaryNetwork_iff {N : Network} :
    IsBinaryNetwork n N ↔
      N.root < N.vertices ∧ N.arcs.Nodup ∧ N.labels.Nodup ∧ N.labels.length = n ∧
        (∀ e ∈ N.arcs, e.1 < N.vertices ∧ e.2 < N.vertices) ∧
        (∀ v < N.vertices, ¬ Relation.TransGen (Arc N) v v) ∧
        indegree N N.root = 0 ∧ outdegree N N.root = 1 ∧
        (∀ v < N.vertices, outdegree N v = 0 ↔ v ∈ N.labels) ∧
        (∀ v ∈ N.labels, v < N.vertices ∧ indegree N v = 1) ∧
        ∀ v < N.vertices, v ≠ N.root → v ∉ N.labels →
          (indegree N v = 1 ∧ outdegree N v = 2) ∨ (indegree N v = 2 ∧ outdegree N v = 1) :=
  Iff.rfl

/-- **Reticulations of a binary network.** For a rooted binary phylogenetic network $N$ on the
taxa $0, \dots, n - 1$, the reticulation number `hybridization N`, the sum over the vertices of
their in-degree minus one, truncated at $0$, is the number $h(N)$ of vertices of in-degree $2$.

Source: derived here; [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent
dissimilarity measures on phylogenetic trees* (Section 3, p. 8)][linz2025order] writes $h(N)$ for
the number of vertices of in-degree $2$. -/
theorem hybridization_eq_length_filter {N : Network} (hN : IsBinaryNetwork n N) :
    hybridization N = ((List.range N.vertices).filter fun v => indegree N v = 2).length := by
  obtain ⟨-, -, -, -, -, -, hroot, -, -, hlab, hother⟩ := hN
  have key : ∀ v ∈ List.range N.vertices,
      indegree N v - 1 = if indegree N v = 2 then 1 else 0 := by
    intro v hv
    by_cases hr : v = N.root
    · subst hr
      simp [hroot]
    by_cases hl : v ∈ N.labels
    · simp [(hlab v hl).2]
    · rcases hother v (List.mem_range.1 hv) hr hl with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  unfold hybridization
  rw [List.map_congr_left key]
  clear key
  induction List.range N.vertices with
  | nil => rfl
  | cons a t ih =>
    by_cases h : indegree N a = 2 <;> simp [h, ih, Nat.add_comm]

/-- **The hybrid number.** $h(T, T')$ is the least number $h(N)$ of reticulations of a rooted
binary phylogenetic network $N$ on the taxa that displays both $T$ and $T'$: each tree embeds in
$N$, its leaves at the vertices carrying their taxa and its edges along pairwise arc-disjoint
directed paths, with the taxa read as natural numbers (`PlaneTree.relabel Fin.val`). Here $h(N)$
is the reticulation number `hybridization N`, which for such a network is its number of vertices
of in-degree $2$ (`hybridization_eq_length_filter`). It is the infimum of a set of natural numbers,
$0$ if the set is empty.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 3, p. 8)][linz2025order], where $N$ displays a tree when a subtree of
$N$ is a subdivision of it. -/
noncomputable def hybridNumber (T T' : PlaneTree (Fin n)) : ℕ :=
  sInf {k | ∃ N : Network, IsBinaryNetwork n N ∧ Displays N (T.relabel Fin.val) ∧
    Displays N (T'.relabel Fin.val) ∧ hybridization N = k}

-- The defining formula of the hybrid number.
theorem hybridNumber_def (T T' : PlaneTree (Fin n)) :
    hybridNumber T T' =
      sInf {k | ∃ N : Network, IsBinaryNetwork n N ∧ Displays N (T.relabel Fin.val) ∧
        Displays N (T'.relabel Fin.val) ∧ hybridization N = k} := by
  rw [hybridNumber]

/-- **The vertices of a minimal subtree.** For a nonempty set $L$ of taxa of a tree $T$, the
clusters of $T$ that meet $L$ and lie inside the cluster of the least common ancestor of $L$, the
taxa in every cluster of $T$ containing $L$ (`lcaCluster`). For a tree whose leaves are distinct
taxa, these clusters stand here for the vertices of the minimal subtree $T(L)$ connecting $L$.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 2, p. 2)][linz2025order]. -/
def spanClusters (T : PlaneTree (Fin n)) (L : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (clusters T).filter fun C => (C ∩ L).Nonempty ∧ C ⊆ lcaCluster Finset.univ (clusters T) L

-- The defining formula of the clusters of a minimal subtree.
theorem spanClusters_def (T : PlaneTree (Fin n)) (L : Finset (Fin n)) :
    spanClusters T L =
      (clusters T).filter fun C =>
        (C ∩ L).Nonempty ∧ C ⊆ lcaCluster Finset.univ (clusters T) L := by
  rw [spanClusters]

/-- **The vertices of the component of the root.** For a set $L$ of taxa of a tree $T$ with root
$\rho$, the clusters of $T$ that meet $L$. For a tree whose leaves are distinct taxa, they stand
here for the vertices other than $\rho$ of the minimal subtree $T(L \cup \{\rho\})$.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 2, p. 2)][linz2025order]. -/
def rootSpanClusters (T : PlaneTree (Fin n)) (L : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (clusters T).filter fun C => (C ∩ L).Nonempty

-- The defining formula of the clusters of the component of the root.
theorem rootSpanClusters_def (T : PlaneTree (Fin n)) (L : Finset (Fin n)) :
    rootSpanClusters T L = (clusters T).filter fun C => (C ∩ L).Nonempty := by
  rw [rootSpanClusters]

/-- **Acyclic agreement forests.** For trees $T$ and $T'$ with root $\rho$, sets of taxa $L_\rho$
and $L_1, \dots, L_k$ give an acyclic agreement forest $\{T_\rho, T_1, \dots, T_k\}$ when:
the sets $L_\rho \cup \{\rho\}, L_1, \dots, L_k$ partition the taxa and $\rho$, with
$L_1, \dots, L_k$ nonempty; $T|L \cong T'|L$ for each of them, compared by clusters; the minimal
subtrees $T(L_\rho \cup \{\rho\}), T(L_1), \dots, T(L_k)$ are vertex-disjoint, and likewise in
$T'$; and the inheritance graph on $T_1, \dots, T_k$ has no directed cycle. Its arc
$(T_i, T_j)$, $i \ne j$, says that the root of $T(L_i)$ is a proper ancestor of the root of
$T(L_j)$ in $T$ or in $T'$, that is, the least common ancestor of $L_j$ has a smaller cluster than
that of $L_i$. The source's inheritance graph also has the vertex $T_\rho$, whose root $\rho$ is
a proper ancestor of every other root and a descendant of none; $T_\rho$ lies on no directed cycle.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 3, pp. 7–9)][linz2025order]. -/
structure IsAcyclicAgreementForest (T T' : PlaneTree (Fin n)) (Lρ : Finset (Fin n))
    (Ls : List (Finset (Fin n))) : Prop where
  /-- The components other than that of the root have taxa. -/
  nonempty : ∀ L ∈ Ls, L.Nonempty
  /-- The sets of taxa are pairwise disjoint. -/
  disjoint : (Lρ :: Ls).Pairwise Disjoint
  /-- Every taxon lies in one of the sets. -/
  cover : ∀ x, x ∈ Lρ ∨ ∃ L ∈ Ls, x ∈ L
  /-- The two trees restrict to the same tree on each set of taxa. -/
  agree : ∀ L ∈ Lρ :: Ls, (restrict T L).map clusters = (restrict T' L).map clusters
  /-- The minimal subtrees of `T` are vertex-disjoint. -/
  disjoint_left : (rootSpanClusters T Lρ :: Ls.map (spanClusters T)).Pairwise Disjoint
  /-- The minimal subtrees of `T'` are vertex-disjoint. -/
  disjoint_right : (rootSpanClusters T' Lρ :: Ls.map (spanClusters T')).Pairwise Disjoint
  /-- The inheritance graph has no directed cycle. -/
  acyclic : ∀ i : Fin Ls.length, ¬ Relation.TransGen
    (fun i j : Fin Ls.length =>
      lcaCluster Finset.univ (clusters T) Ls[j] ⊂ lcaCluster Finset.univ (clusters T) Ls[i] ∨
        lcaCluster Finset.univ (clusters T') Ls[j] ⊂ lcaCluster Finset.univ (clusters T') Ls[i]) i i

/-- **The maximum acyclic agreement forest number.** $m_a(T, T')$ is the least number $k$ of
components other than that of the root of an acyclic agreement forest $\{T_\rho, T_1, \dots,
T_k\}$ for $T$ and $T'$. It is the infimum of a set of natural numbers, $0$ if the set is empty.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 3, p. 9)][linz2025order]. -/
noncomputable def acyclicAgreementNumber (T T' : PlaneTree (Fin n)) : ℕ :=
  sInf {k | ∃ Lρ Ls, IsAcyclicAgreementForest T T' Lρ Ls ∧ Ls.length = k}

-- The defining formula of the maximum acyclic agreement forest number.
theorem acyclicAgreementNumber_def (T T' : PlaneTree (Fin n)) :
    acyclicAgreementNumber T T' =
      sInf {k | ∃ Lρ Ls, IsAcyclicAgreementForest T T' Lρ Ls ∧ Ls.length = k} := by
  rw [acyclicAgreementNumber]

open Classical in
/-- **HOP MEASURE as a decision problem.** A bitstring that decodes to $(n, c, c', k)$ is a
yes-instance when $c$ and $c'$ are the preorder codes `encodeTree` of trees $T$ and $T'$ whose
leaves are the taxa $0, \dots, n - 1$, each once, with $d^*_{\mathrm{HOP}}(T, T') \le k$; every
other bitstring is a no-instance. In the code of a tree, a leaf $x$ is $0, x$ and a vertex with
subtrees $T_1$ and $T_2$ is $1$ followed by the codes of $T_1$ and $T_2$.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 3.2, Corollary 1, p. 19)][linz2025order], which concerns computing
$d^*_{\mathrm{HOP}}(T, T')$. -/
noncomputable def hopMeasureDec : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := ℕ × List ℕ × List ℕ × ℕ) x with
  | some (m, c, c', k) => decide (∃ T T' : PlaneTree (Fin m),
      T.leaves = (Finset.univ : Finset (Fin m)).val ∧
        T'.leaves = (Finset.univ : Finset (Fin m)).val ∧
        encodeTree (T.relabel Fin.val) = c ∧ encodeTree (T'.relabel Fin.val) = c' ∧
          hopMeasure T T' ≤ k)
  | none => false

open Classical in
-- The defining formula of HOP MEASURE as a decision problem.
theorem hopMeasureDec_def (x : List Bool) :
    hopMeasureDec x =
      match MetaMathlibExt.BitstringEncoding.bitDecode (α := ℕ × List ℕ × List ℕ × ℕ) x with
      | some (m, c, c', k) => decide (∃ T T' : PlaneTree (Fin m),
          T.leaves = (Finset.univ : Finset (Fin m)).val ∧
            T'.leaves = (Finset.univ : Finset (Fin m)).val ∧
            encodeTree (T.relabel Fin.val) = c ∧ encodeTree (T'.relabel Fin.val) = c' ∧
              hopMeasure T T' ≤ k)
      | none => false := by
  rw [hopMeasureDec]
  rfl

open Classical in
/-- **HYBRID NUMBER as a decision problem.** A bitstring that decodes to $(n, c, c', k)$ is a
yes-instance when $c$ and $c'$ are the preorder codes `encodeTree` of trees $T$ and $T'$ whose
leaves are the taxa $0, \dots, n - 1$, each once, with $h(T, T') \le k$; every other bitstring is a
no-instance. In the code of a tree, a leaf $x$ is $0, x$ and a vertex with subtrees $T_1$ and $T_2$
is $1$ followed by the codes of $T_1$ and $T_2$.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 3, p. 9)][linz2025order], which concerns computing $h(T, T')$. -/
noncomputable def hybridNumberDec : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := ℕ × List ℕ × List ℕ × ℕ) x with
  | some (m, c, c', k) => decide (∃ T T' : PlaneTree (Fin m),
      T.leaves = (Finset.univ : Finset (Fin m)).val ∧
        T'.leaves = (Finset.univ : Finset (Fin m)).val ∧
        encodeTree (T.relabel Fin.val) = c ∧ encodeTree (T'.relabel Fin.val) = c' ∧
          hybridNumber T T' ≤ k)
  | none => false

open Classical in
-- The defining formula of HYBRID NUMBER as a decision problem.
theorem hybridNumberDec_def (x : List Bool) :
    hybridNumberDec x =
      match MetaMathlibExt.BitstringEncoding.bitDecode (α := ℕ × List ℕ × List ℕ × ℕ) x with
      | some (m, c, c', k) => decide (∃ T T' : PlaneTree (Fin m),
          T.leaves = (Finset.univ : Finset (Fin m)).val ∧
            T'.leaves = (Finset.univ : Finset (Fin m)).val ∧
            encodeTree (T.relabel Fin.val) = c ∧ encodeTree (T'.relabel Fin.val) = c' ∧
              hybridNumber T T' ≤ k)
      | none => false := by
  rw [hybridNumberDec]
  rfl

/-- **The HOP distance is symmetric.** For every ordering $\sigma$ and trees $T$ and $T'$,
$d^\sigma_{\mathrm{HOP}}(T, T') = d^\sigma_{\mathrm{HOP}}(T', T)$.

Source: derived here. -/
theorem hopDist_comm (σ : Equiv.Perm (Fin n)) (T T' : PlaneTree (Fin n)) :
    hopDist σ T T' = hopDist σ T' T := by
  unfold hopDist
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h₁, hu₁, hv₁, hmax₁⟩ :=
    Cslib.Algorithms.Lean.longestCommonSubsequence_correct (hopBlock σ T i) (hopBlock σ T' i)
  obtain ⟨h₂, hu₂, hv₂, hmax₂⟩ :=
    Cslib.Algorithms.Lean.longestCommonSubsequence_correct (hopBlock σ T' i) (hopBlock σ T i)
  have := hmax₁ _ hv₂ hu₂
  have := hmax₂ _ hv₁ hu₁
  omega

/-- **The HOP measure is symmetric.** For all trees $T$ and $T'$,
$d^*_{\mathrm{HOP}}(T, T') = d^*_{\mathrm{HOP}}(T', T)$.

Source: derived here. -/
theorem hopMeasure_comm (T T' : PlaneTree (Fin n)) : hopMeasure T T' = hopMeasure T' T := by
  have h : (fun σ : Equiv.Perm (Fin n) => hopDist σ T T') = fun σ => hopDist σ T' T :=
    funext fun σ => hopDist_comm σ T T'
  simp only [hopMeasure, h]

/-- **The HOP measure is not a metric.** On the taxa $x_1, \dots, x_6$, written $0, \dots, 5$, let
$S = (((((x_1, x_2), x_3), x_4), x_5), x_6)$, $S' = (((((x_4, x_5), x_6), x_1), x_2), x_3)$ and
$R = (((x_4, x_5), x_6), (x_3, (x_2, x_1)))$. Then
$d^*_{\mathrm{HOP}}(S, R) + d^*_{\mathrm{HOP}}(R, S') < d^*_{\mathrm{HOP}}(S, S')$: the HOP
measure violates the triangle inequality.

Source: derived here; the trees are those of [S. Linz, K. St. John, C. Semple and K. Wicke,
*Order-dependent dissimilarity measures on phylogenetic trees* (Figure 7, p. 14)][linz2025order],
which gives $d^*_{\mathrm{HOP}}(S, S') = 3$ and $d^*_{\mathrm{HOP}}(S, R) =
d^*_{\mathrm{HOP}}(S', R) = 1$. -/
theorem hopMeasure_not_metric :
    let S : PlaneTree (Fin 6) := .node (.node (.node (.node (.node (.leaf 0) (.leaf 1))
      (.leaf 2)) (.leaf 3)) (.leaf 4)) (.leaf 5)
    let S' : PlaneTree (Fin 6) := .node (.node (.node (.node (.node (.leaf 3) (.leaf 4))
      (.leaf 5)) (.leaf 0)) (.leaf 1)) (.leaf 2)
    let R : PlaneTree (Fin 6) := .node (.node (.node (.leaf 3) (.leaf 4)) (.leaf 5))
      (.node (.leaf 2) (.node (.leaf 1) (.leaf 0)))
    S.leaves = (Finset.univ : Finset (Fin 6)).val ∧ S'.leaves = (Finset.univ : Finset (Fin 6)).val ∧
      R.leaves = (Finset.univ : Finset (Fin 6)).val ∧
      hopMeasure S R + hopMeasure R S' < hopMeasure S S' := by
  -- The left side is bounded by two explicit orderings; the right side is checked over all
  -- `720` orderings. The distances are computed with `hopDistEval` (`hopDist_eq_eval`).
  intro S S' R
  let τ : Equiv.Perm (Fin 6) := ⟨![1, 2, 3, 0, 4, 5], ![3, 0, 1, 2, 4, 5], by decide, by decide⟩
  have e₁ : hopDistEval τ S R ≤ 1 := by decide +kernel
  have e₂ : hopDistEval 1 R S' ≤ 1 := by decide +kernel
  have e₃ : ∀ σ : Equiv.Perm (Fin 6), 3 ≤ hopDistEval σ S S' := by decide +kernel
  have h₁ : hopMeasure S R ≤ 1 :=
    (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ τ))).trans
      (hopDist_eq_eval ▸ e₁)
  have h₂ : hopMeasure R S' ≤ 1 :=
    (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ 1))).trans
      (hopDist_eq_eval ▸ e₂)
  have h₃ : 3 ≤ hopMeasure S S' := Finset.le_min' _ _ _ fun d hd => by
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hd
    exact hopDist_eq_eval ▸ e₃ σ
  refine ⟨by decide, by decide, by decide, by omega⟩

end Domains.Biology.Phylogenetics.HOPMeasure
