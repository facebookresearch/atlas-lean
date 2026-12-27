/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.HistorySubpartitionDAG

/-!
# Histories are labelled trees

Dumm, Barker, Howard-Snyder, DeWitt and Matsen show that the histories, the history sDAGs in which
the universal ancestor has one child and every node-clade pair has exactly one descending edge,
correspond to the isomorphism classes of rooted trees without unifurcations whose vertices carry
labels, with distinct labels on distinct leaves. The histories, the labelled trees (the rooted
ordered trees `EulerTourTree.Tree Y`) and the history of a labelled tree are those of
`CSLibExt.Bioinformatics.Phylogenetics.HistorySubpartitionDAG`.

## References

* W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing and
  extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
  J. Math. Biol. 87 (2023), 75, the section Histories and the history sDAG and Lemmas 19–21 of
  Appendix A.
-/

public section

namespace WantedExt.Biology.Phylogenetics.HistorySubpartitionDAGWanted

open Cslib.Bioinformatics.Phylogenetics.HistorySubpartitionDAG
open Cslib.Algorithms.Lean

/-- **Histories are labelled trees.** Let $Y$ be a type of labels. A labelled tree on $Y$ is a
finite rooted tree whose vertices, internal ones included, carry labels in $Y$; it is valid when no
vertex has exactly one child and distinct leaves carry distinct labels. Its history $(V_t, E_t)$
consists of the universal ancestor $\rho$ and the nodes $(\varphi(w), \{C_{w'}\})$ of its vertices
$w$, each the label $\varphi(w)$ of $w$ with the sets $C_{w'}$ of leaf labels below the children
$w'$ of $w$, together with the edge from $\rho$ to the node of the root and the edges between the
nodes of the ends of the edges of the tree. Then:

1. the history of every valid labelled tree is a history: a history sDAG in which $\rho$ has
   exactly one child and every node-clade pair has exactly one descending edge;
2. every history on $Y$ is the history of some valid labelled tree;
3. two valid labelled trees have the same history exactly when they are isomorphic, one being
   obtained from the other by reordering the children of vertices.

So histories are in bijection with the isomorphism classes of valid labelled trees.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Lemma 20 (item 1) and Lemmas 19 and 21 (items 2 and 3) in
Appendix A, and the beginning of the section Histories and the history sDAG. -/
theorem_wanted historyOf_bijective {Y : Type*} [DecidableEq Y] :
    (∀ t : EulerTourTree.Tree Y, LabeledTree.IsValid t →
      IsHistory (LabeledTree.historyOf t).1 (LabeledTree.historyOf t).2) ∧
    (∀ (V : Finset (SDAGNode Y)) (E : Finset (SDAGNode Y × SDAGNode Y)), IsHistory V E →
      ∃ t : EulerTourTree.Tree Y, LabeledTree.IsValid t ∧ LabeledTree.historyOf t = (V, E)) ∧
    ∀ t t' : EulerTourTree.Tree Y, LabeledTree.IsValid t → LabeledTree.IsValid t' →
      (LabeledTree.historyOf t = LabeledTree.historyOf t' ↔ LabeledTree.Iso t t')

end WantedExt.Biology.Phylogenetics.HistorySubpartitionDAGWanted
