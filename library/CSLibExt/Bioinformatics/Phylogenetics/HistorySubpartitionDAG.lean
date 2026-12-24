/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.EulerTourTree
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Logic.Relation

/-!
# History subpartition DAGs

A history subpartition DAG (history sDAG) on a set $Y$ of labels stores a collection of rooted trees
whose vertices, internal ones included, carry labels in $Y$. Its nodes are a universal ancestor
$\rho$ and pairs $(\ell, U)$ of a label $\ell$ and a subpartition $U$: the empty family, for a leaf,
or a family of at least two pairwise disjoint nonempty clades, the sets of leaf labels below the
children. Every node is reachable from $\rho$, no edge enters $\rho$, an edge from $(\ell_1, U_1)$
leads to a node whose clade union lies in $U_1$, and every clade of every node has an edge
descending from it. A history is a history sDAG in which $\rho$ has one child and each clade of
each node has exactly one descending edge.

## Main definitions

* `IsSubpartition`, `SDAGNode`, `cladeUnion`: subpartitions, the nodes of a history sDAG and their
  clade unions.
* `IsHistorySDAG`, `IsHistory`: history sDAGs and histories.
* `historiesIn`, `sdagOf`, `containedHistories`: the histories in a history sDAG, the history sDAG
  constructed from a finite collection of graphs, and the histories in that one.
* `LabeledTree.IsValid`, `LabeledTree.Iso`, `LabeledTree.historyOf`: for labelled trees, the
  rooted ordered trees `EulerTourTree.Tree Y` whose vertices carry labels in `Y`, those without
  unifurcations and with distinct leaf labels, their isomorphisms (reordering children), and the
  history of a labelled tree.

## Main results

* `IsHistorySDAG.mem_cladeUnion_iff`: the labels of the leaves reachable from a node are its clade
  union.
* `IsHistorySDAG.isHistory_iff`: a history sDAG is a history exactly when every node has at most
  one parent (`Relator.LeftUnique` of the edge relation) and one edge leaves $\rho$.
* `IsHistorySDAG.not_transGen_self`: history sDAGs are acyclic.
* `IsHistorySDAG.union`, `isHistorySDAG_sdagOf`, `subset_containedHistories`: graph unions of
  history sDAGs are history sDAGs, and the history sDAG constructed from finitely many histories
  contains each of them.
* `IsHistorySDAG.sdagOf_historiesIn`: a history sDAG is the one constructed from the histories it
  contains.

The correspondence between histories and isomorphism classes of valid labelled trees is stated in
`WantedExt.Biology.Phylogenetics.HistorySubpartitionDAGWanted`.

## Conventions

Clades are finite sets of labels, and node and edge sets are finite. A graph is a pair of a finite
set `V` of nodes and a finite set `E ⊆ V × V` of directed edges; `ρ` is `SDAGNode.ua`. The history
sDAG constructed from a collection contains `ρ` even when the collection is empty. A labelled tree
is a vertex with its label and the ordered list of its child subtrees, empty for a leaf.

## References

* W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing and
  extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
  J. Math. Biol. 87 (2023), 75, the section Histories and the history sDAG (Definitions 1–7,
  Observations 1–2, Lemmas 3–8) and Appendix A.
-/

public section

namespace Cslib.Bioinformatics.Phylogenetics.HistorySubpartitionDAG

open Cslib.Algorithms.Lean

/-- **Nodes of a history sDAG.** For a type $Y$ of labels, a node of a history subpartition DAG is
either the universal ancestor $\rho$ or a pair $(\ell, U)$ of a label $\ell \in Y$ and a finite
family $U$ of finite sets of labels, its subpartition, whose members are its child clades.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Definition 3 (the node set and the universal ancestor node), with
finite clades here. -/
inductive SDAGNode (Y : Type*) where
  /-- The universal ancestor node `ρ`. -/
  | ua : SDAGNode Y
  /-- The node with label `ℓ` and subpartition `U`. -/
  | node (ℓ : Y) (U : Finset (Finset Y)) : SDAGNode Y
  deriving DecidableEq

variable {Y : Type*} [DecidableEq Y]

/-! ### Definitions -/

/-- **Subpartitions.** For a type $Y$ of labels, a finite family $U$ of finite sets of labels is a
subpartition when it is empty or consists of at least two pairwise disjoint nonempty sets, its
clades: every member is nonempty, distinct members are disjoint, and $U$ does not have exactly one
member.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Definition 1 (the set $\mathrm{Part}(Y)$), for finite clades. -/
def IsSubpartition (U : Finset (Finset Y)) : Prop :=
  (∀ C ∈ U, C.Nonempty) ∧ (∀ C ∈ U, ∀ D ∈ U, C ≠ D → Disjoint C D) ∧ U.card ≠ 1

instance decidablePredIsSubpartition : DecidablePred (IsSubpartition (Y := Y)) := fun U =>
  inferInstanceAs (Decidable ((∀ C ∈ U, C.Nonempty) ∧ (∀ C ∈ U, ∀ D ∈ U, C ≠ D → Disjoint C D) ∧
    U.card ≠ 1))

omit [DecidableEq Y] in
-- Unfolds `IsSubpartition`.
theorem isSubpartition_iff (U : Finset (Finset Y)) :
    IsSubpartition U ↔
      (∀ C ∈ U, C.Nonempty) ∧ (∀ C ∈ U, ∀ D ∈ U, C ≠ D → Disjoint C D) ∧ U.card ≠ 1 :=
  Iff.rfl

/-- **Clade union.** For a node $v = (\ell, U)$ of a history sDAG, with label $\ell$ and
subpartition $U$, its clade union $\mathrm{CU}(v)$ is $\{\ell\}$ if $U$ is empty and the union of
the members of $U$ otherwise. At the universal ancestor $\rho$ it is $\emptyset$.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Definition 3 (the clade union). -/
def cladeUnion : SDAGNode Y → Finset Y
  | .ua => ∅
  | .node ℓ U => if U = ∅ then {ℓ} else U.biUnion id

-- Unfolds `cladeUnion` at the universal ancestor.
theorem cladeUnion_ua : cladeUnion (SDAGNode.ua : SDAGNode Y) = ∅ := by
  rw [cladeUnion]

-- Unfolds `cladeUnion` at a node.
theorem cladeUnion_node (ℓ : Y) (U : Finset (Finset Y)) :
    cladeUnion (SDAGNode.node ℓ U) = if U = ∅ then {ℓ} else U.biUnion id := by
  rw [cladeUnion]

/-- **Edge relation.** For a finite set $E$ of directed edges between nodes of a history sDAG, the
relation that holds from $a$ to $b$ when $(a, b) \in E$; $b$ is reachable from $a$ when the two are
related by its reflexive and transitive closure.

Source: derived here. -/
def Edge (E : Finset (SDAGNode Y × SDAGNode Y)) (a b : SDAGNode Y) : Prop :=
  (a, b) ∈ E

instance decidableRelEdge (E : Finset (SDAGNode Y × SDAGNode Y)) : DecidableRel (Edge E) :=
  fun a b => inferInstanceAs (Decidable ((a, b) ∈ E))

omit [DecidableEq Y] in
-- Unfolds `Edge`.
theorem edge_iff (E : Finset (SDAGNode Y × SDAGNode Y)) (a b : SDAGNode Y) :
    Edge E a b ↔ (a, b) ∈ E :=
  Iff.rfl

/-- **History sDAG.** For a type $Y$ of labels, a finite set $V$ of nodes and a finite set $E$ of
directed edges, $(V, E)$ is a history subpartition DAG on $Y$ when:

1. the universal ancestor $\rho$ is in $V$, and the subpartition of every other node of $V$ is
   empty or a family of at least two pairwise disjoint nonempty clades;
2. both ends of every edge are in $V$;
3. every node of $V$ is reachable from $\rho$, and no edge enters $\rho$;
4. for every edge from a node $(\ell_1, U_1)$ to a node $v_2$, the clade union $\mathrm{CU}(v_2)$ is
   in $U_1$: the edge descends from the node-clade pair $((\ell_1, U_1), \mathrm{CU}(v_2))$;
5. for every node $v = (\ell, U)$ of $V$ and every clade $C \in U$, some edge descends from the pair
   $(v, C)$: it goes from $v$ to a node with clade union $C$.

Here the clade union $\mathrm{CU}(\ell, U)$ is $\{\ell\}$ if $U$ is empty and the union of the
members of $U$ otherwise.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Definitions 2 and 3, for finite node and edge sets. -/
structure IsHistorySDAG (V : Finset (SDAGNode Y)) (E : Finset (SDAGNode Y × SDAGNode Y)) :
    Prop where
  /-- The universal ancestor is a node. -/
  ua_mem : SDAGNode.ua ∈ V
  /-- The subpartition of every other node is a subpartition. -/
  isSubpartition : ∀ ℓ U, SDAGNode.node ℓ U ∈ V → IsSubpartition U
  /-- Both ends of every edge are nodes. -/
  edge_mem : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V
  /-- Every node is reachable from the universal ancestor. -/
  reachable : ∀ v ∈ V, Relation.ReflTransGen (Edge E) SDAGNode.ua v
  /-- No edge enters the universal ancestor. -/
  not_mem_to_ua : ∀ v, (v, SDAGNode.ua) ∉ E
  /-- Every edge from a node other than the universal ancestor descends from a node-clade pair. -/
  descends : ∀ ℓ U w, (SDAGNode.node ℓ U, w) ∈ E → cladeUnion w ∈ U
  /-- Some edge descends from every node-clade pair. -/
  exists_descending : ∀ ℓ U, SDAGNode.node ℓ U ∈ V → ∀ C ∈ U,
    ∃ w, (SDAGNode.node ℓ U, w) ∈ E ∧ cladeUnion w = C

/-- **History.** For a type $Y$ of labels, a history sDAG $(V, E)$ on $Y$ is a history when the
universal ancestor $\rho$ has exactly one child, that is, exactly one edge leaves $\rho$, and every
node-clade pair has exactly one descending edge: for every node $v = (\ell, U)$ of $V$ and every
clade $C \in U$, exactly one edge goes from $v$ to a node with clade union $C$.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Definition 4. -/
def IsHistory (V : Finset (SDAGNode Y)) (E : Finset (SDAGNode Y × SDAGNode Y)) : Prop :=
  IsHistorySDAG V E ∧ (E.filter fun e => e.1 = SDAGNode.ua).card = 1 ∧
    ∀ ℓ U, SDAGNode.node ℓ U ∈ V → ∀ C ∈ U,
      (E.filter fun e => e.1 = SDAGNode.node ℓ U ∧ cladeUnion e.2 = C).card = 1

-- Unfolds `IsHistory`.
theorem isHistory_def (V : Finset (SDAGNode Y)) (E : Finset (SDAGNode Y × SDAGNode Y)) :
    IsHistory V E ↔ IsHistorySDAG V E ∧ (E.filter fun e => e.1 = SDAGNode.ua).card = 1 ∧
      ∀ ℓ U, SDAGNode.node ℓ U ∈ V → ∀ C ∈ U,
        (E.filter fun e => e.1 = SDAGNode.node ℓ U ∧ cladeUnion e.2 = C).card = 1 :=
  Iff.rfl

/-- **Histories in a history sDAG.** For a type $Y$ of labels, a finite set $V$ of nodes and a
finite set $E$ of directed edges, the finite set of the histories $(V', E')$ in $(V, E)$: the
histories with $V' \subseteq V$ and $E' \subseteq E$.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Definition 7 (trims, and histories in a history sDAG). -/
noncomputable def historiesIn (V : Finset (SDAGNode Y)) (E : Finset (SDAGNode Y × SDAGNode Y)) :
    Finset (Finset (SDAGNode Y) × Finset (SDAGNode Y × SDAGNode Y)) := by
  classical
  exact (V.powerset ×ˢ E.powerset).filter fun t => IsHistory t.1 t.2

/-- **History sDAG constructed from a collection.** For a type $Y$ of labels and a finite collection
$T$ of graphs $(V_t, E_t)$, the graph $(\{\rho\} \cup \bigcup_{t \in T} V_t,
\bigcup_{t \in T} E_t)$: the graph union of the members of $T$, together with the universal
ancestor $\rho$.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Definition 6 (the graph union of the histories in $T$, each of which
contains $\rho$); adding $\rho$ for the empty collection is introduced here. -/
def sdagOf (T : Finset (Finset (SDAGNode Y) × Finset (SDAGNode Y × SDAGNode Y))) :
    Finset (SDAGNode Y) × Finset (SDAGNode Y × SDAGNode Y) :=
  (insert SDAGNode.ua (T.biUnion Prod.fst), T.biUnion Prod.snd)

-- Unfolds `sdagOf`.
theorem sdagOf_def (T : Finset (Finset (SDAGNode Y) × Finset (SDAGNode Y × SDAGNode Y))) :
    sdagOf T = (insert SDAGNode.ua (T.biUnion Prod.fst), T.biUnion Prod.snd) := by
  rw [sdagOf]

/-- **Histories in the history sDAG of a collection.** For a type $Y$ of labels and a finite
collection $T$ of graphs, the finite set $D(T)$ of the histories in the graph constructed from $T$,
the graph union of the members of $T$ together with the universal ancestor $\rho$; for a collection
of histories, it is the set of the histories in the history sDAG constructed from $T$.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Definition 7 (the collection $D(T)$). -/
noncomputable def containedHistories
    (T : Finset (Finset (SDAGNode Y) × Finset (SDAGNode Y × SDAGNode Y))) :
    Finset (Finset (SDAGNode Y) × Finset (SDAGNode Y × SDAGNode Y)) :=
  historiesIn (sdagOf T).1 (sdagOf T).2

-- Unfolds `containedHistories`.
theorem containedHistories_def
    (T : Finset (Finset (SDAGNode Y) × Finset (SDAGNode Y × SDAGNode Y))) :
    containedHistories T = historiesIn (sdagOf T).1 (sdagOf T).2 := by
  rw [containedHistories]

/-! ### Labelled trees

A labelled tree on a type `Y` of labels is a rooted ordered tree `EulerTourTree.Tree Y`: a vertex
with its label and the ordered list of its child subtrees. -/

namespace LabeledTree

variable {Y : Type*}

mutual
/-- **Leaf labels of a labelled tree.** For a labelled tree $t$, the multiset of the labels of its
leaves, the vertices without children, each counted once per leaf.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Definition 23 in Appendix A (the leaves $L(t)$ and the labelling
$\varphi$). -/
def leafLabels : EulerTourTree.Tree Y → Multiset Y
  | .node ℓ [] => {ℓ}
  | .node _ (c :: cs) => leafLabels c + leafLabelsList cs

/-- **Leaf labels of a list of labelled trees.** For a list of labelled trees, the multiset of the
labels of the leaves of all its trees, each counted once per leaf.

Source: derived here. -/
def leafLabelsList : List (EulerTourTree.Tree Y) → Multiset Y
  | [] => 0
  | c :: cs => leafLabels c + leafLabelsList cs
end

-- Unfolds `leafLabels` at a leaf.
theorem leafLabels_node_nil (ℓ : Y) : leafLabels (.node ℓ []) = {ℓ} := by
  rw [leafLabels]

-- Unfolds `leafLabels` at a vertex with children.
theorem leafLabels_node_cons (ℓ : Y) (c : EulerTourTree.Tree Y)
    (cs : List (EulerTourTree.Tree Y)) :
    leafLabels (.node ℓ (c :: cs)) = leafLabels c + leafLabelsList cs := by
  rw [leafLabels]

-- Unfolds `leafLabelsList` at the empty list.
theorem leafLabelsList_nil : leafLabelsList ([] : List (EulerTourTree.Tree Y)) = 0 := by
  rw [leafLabelsList]

-- Unfolds `leafLabelsList` at a nonempty list.
theorem leafLabelsList_cons (c : EulerTourTree.Tree Y) (cs : List (EulerTourTree.Tree Y)) :
    leafLabelsList (c :: cs) = leafLabels c + leafLabelsList cs := by
  rw [leafLabelsList]

mutual
/-- **Labelled trees without unifurcations.** A labelled tree has no unifurcation when no vertex has
exactly one child.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Definition 23 in Appendix A (no node with exactly one child). -/
def NoUnifurcation : EulerTourTree.Tree Y → Prop
  | .node _ cs => cs.length ≠ 1 ∧ NoUnifurcationList cs

/-- **Lists of labelled trees without unifurcations.** A list of labelled trees has no unifurcation
when no vertex of any of its trees has exactly one child.

Source: derived here. -/
def NoUnifurcationList : List (EulerTourTree.Tree Y) → Prop
  | [] => True
  | c :: cs => NoUnifurcation c ∧ NoUnifurcationList cs
end

-- Unfolds `NoUnifurcation`.
theorem noUnifurcation_node (ℓ : Y) (cs : List (EulerTourTree.Tree Y)) :
    NoUnifurcation (.node ℓ cs) ↔ cs.length ≠ 1 ∧ NoUnifurcationList cs := by
  rw [NoUnifurcation]

-- Unfolds `NoUnifurcationList` at the empty list.
theorem noUnifurcationList_nil : NoUnifurcationList ([] : List (EulerTourTree.Tree Y)) ↔ True := by
  rw [NoUnifurcationList]

-- Unfolds `NoUnifurcationList` at a nonempty list.
theorem noUnifurcationList_cons (c : EulerTourTree.Tree Y) (cs : List (EulerTourTree.Tree Y)) :
    NoUnifurcationList (c :: cs) ↔ NoUnifurcation c ∧ NoUnifurcationList cs := by
  rw [NoUnifurcationList]

/-- **Valid labelled trees.** A labelled tree $t$ is valid when no vertex has exactly one child and
distinct leaves carry distinct labels: the leaf labelling is injective, while internal labels may
repeat.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Definition 23 in Appendix A (no node with exactly one child, and
labels on leaf vertices unique). -/
def IsValid (t : EulerTourTree.Tree Y) : Prop :=
  NoUnifurcation t ∧ (leafLabels t).Nodup

-- Unfolds `IsValid`.
theorem isValid_iff (t : EulerTourTree.Tree Y) :
    IsValid t ↔ NoUnifurcation t ∧ (leafLabels t).Nodup :=
  Iff.rfl

/-- **Isomorphic labelled trees.** Two labelled trees are isomorphic when their roots have the same
label and the children of one can be reordered so that corresponding children are isomorphic.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Definition 24 in Appendix A (isomorphism of labeled trees, given
there by a bijection between the vertices that preserves labels and edges). -/
inductive Iso : EulerTourTree.Tree Y → EulerTourTree.Tree Y → Prop
  /-- Same root label, and children isomorphic after reordering. -/
  | node {ℓ : Y} {cs cs' ds : List (EulerTourTree.Tree Y)} :
      List.Forall₂ Iso cs ds → ds.Perm cs' → Iso (.node ℓ cs) (.node ℓ cs')

variable [DecidableEq Y]

/-- **Clade of a labelled tree.** For a labelled tree $t$, the finite set of the labels of its
leaves.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Lemma 20 in Appendix A (the set $C_w$ of leaf labels below a
node $w$). -/
def clade (t : EulerTourTree.Tree Y) : Finset Y :=
  (leafLabels t).toFinset

-- Unfolds `clade`.
theorem clade_def (t : EulerTourTree.Tree Y) : clade t = (leafLabels t).toFinset := by
  rw [clade]

/-- **Node of the root of a labelled tree.** For a labelled tree $t$ with root label $\ell$ and
children $t_1, \dots, t_k$, the history sDAG node $(\ell, \{C_1, \dots, C_k\})$ whose
subpartition consists of the clades $C_i$, the sets of leaf labels of the children; it is
$(\ell, \emptyset)$ for a leaf.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Lemma 20 in Appendix A (the node $v_w$ of a vertex $w$). -/
def rootNode : EulerTourTree.Tree Y → SDAGNode Y
  | .node ℓ cs => .node ℓ (cs.map clade).toFinset

-- Unfolds `rootNode`.
theorem rootNode_node (ℓ : Y) (cs : List (EulerTourTree.Tree Y)) :
    rootNode (.node ℓ cs) = .node ℓ (cs.map clade).toFinset := by
  rw [rootNode]

mutual
/-- **Nodes of a labelled tree.** For a labelled tree $t$, the finite set of the history sDAG nodes
of its vertices: for each vertex $w$, the node of the root of the subtree at $w$, its label paired
with the clades of its children.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Lemma 20 in Appendix A (the nodes $v_w$ of the set $V_t$). -/
def treeNodes : EulerTourTree.Tree Y → Finset (SDAGNode Y)
  | .node ℓ cs => insert (rootNode (.node ℓ cs)) (treeNodesList cs)

/-- **Nodes of a list of labelled trees.** For a list of labelled trees, the finite set of the
history sDAG nodes of the vertices of all its trees, each the label of the vertex paired with the
clades of its children.

Source: derived here. -/
def treeNodesList : List (EulerTourTree.Tree Y) → Finset (SDAGNode Y)
  | [] => ∅
  | c :: cs => treeNodes c ∪ treeNodesList cs
end

-- Unfolds `treeNodes`.
theorem treeNodes_node (ℓ : Y) (cs : List (EulerTourTree.Tree Y)) :
    treeNodes (.node ℓ cs) = insert (rootNode (.node ℓ cs)) (treeNodesList cs) := by
  rw [treeNodes]

-- Unfolds `treeNodesList` at the empty list.
theorem treeNodesList_nil : treeNodesList ([] : List (EulerTourTree.Tree Y)) = ∅ := by
  rw [treeNodesList]

-- Unfolds `treeNodesList` at a nonempty list.
theorem treeNodesList_cons (c : EulerTourTree.Tree Y) (cs : List (EulerTourTree.Tree Y)) :
    treeNodesList (c :: cs) = treeNodes c ∪ treeNodesList cs := by
  rw [treeNodesList]

mutual
/-- **Edges of a labelled tree.** For a labelled tree $t$, the finite set of the pairs of history
sDAG nodes of the ends of its edges: for each vertex and each child, the pair of their nodes.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Lemma 20 in Appendix A (the edges $(v_{w_1}, v_{w_2})$ of the
set $E_t$). -/
def treeEdges : EulerTourTree.Tree Y → Finset (SDAGNode Y × SDAGNode Y)
  | .node ℓ cs =>
    (cs.map fun c => (rootNode (.node ℓ cs), rootNode c)).toFinset ∪ treeEdgesList cs

/-- **Edges of a list of labelled trees.** For a list of labelled trees, the finite set of the pairs
of history sDAG nodes of the ends of the edges of all its trees.

Source: derived here. -/
def treeEdgesList : List (EulerTourTree.Tree Y) → Finset (SDAGNode Y × SDAGNode Y)
  | [] => ∅
  | c :: cs => treeEdges c ∪ treeEdgesList cs
end

-- Unfolds `treeEdges`.
theorem treeEdges_node (ℓ : Y) (cs : List (EulerTourTree.Tree Y)) :
    treeEdges (.node ℓ cs) =
      (cs.map fun c => (rootNode (.node ℓ cs), rootNode c)).toFinset ∪ treeEdgesList cs := by
  rw [treeEdges]

-- Unfolds `treeEdgesList` at the empty list.
theorem treeEdgesList_nil : treeEdgesList ([] : List (EulerTourTree.Tree Y)) = ∅ := by
  rw [treeEdgesList]

-- Unfolds `treeEdgesList` at a nonempty list.
theorem treeEdgesList_cons (c : EulerTourTree.Tree Y) (cs : List (EulerTourTree.Tree Y)) :
    treeEdgesList (c :: cs) = treeEdges c ∪ treeEdgesList cs := by
  rw [treeEdgesList]

/-- **History of a labelled tree.** For a labelled tree $t$ with labels in $Y$, the graph
$(V_t, E_t)$: $V_t$ consists of the universal ancestor $\rho$ and, for each vertex $w$, the node
$v_w = (\varphi(w), \{C_{w'} : w' \text{ a child of } w\})$ of its label $\varphi(w)$ and the clades
$C_{w'}$, the sets of leaf labels below its children; $E_t$ consists of the edge from $\rho$ to the
node of the root and the edges $(v_{w_1}, v_{w_2})$ for the edges $(w_1, w_2)$ of $t$.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Lemma 20 in Appendix A (the graph $(V_t, E_t)$ of a labeled
tree). -/
def historyOf (t : EulerTourTree.Tree Y) :
    Finset (SDAGNode Y) × Finset (SDAGNode Y × SDAGNode Y) :=
  (insert SDAGNode.ua (treeNodes t), insert (SDAGNode.ua, rootNode t) (treeEdges t))

-- Unfolds `historyOf`.
theorem historyOf_def (t : EulerTourTree.Tree Y) :
    historyOf t =
      (insert SDAGNode.ua (treeNodes t), insert (SDAGNode.ua, rootNode t) (treeEdges t)) := by
  rw [historyOf]

end LabeledTree

/-! ### Basic facts -/

section Basic

variable {V : Finset (SDAGNode Y)} {E : Finset (SDAGNode Y × SDAGNode Y)}

theorem mem_historiesIn {t : Finset (SDAGNode Y) × Finset (SDAGNode Y × SDAGNode Y)} :
    t ∈ historiesIn V E ↔ t.1 ⊆ V ∧ t.2 ⊆ E ∧ IsHistory t.1 t.2 := by
  classical
  unfold historiesIn
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset, and_assoc]

private theorem subset_cladeUnion {ℓ : Y} {U : Finset (Finset Y)} {C : Finset Y} (hC : C ∈ U) :
    C ⊆ cladeUnion (SDAGNode.node ℓ U) := by
  have hU : U ≠ ∅ := Finset.ne_empty_of_mem hC
  simp only [cladeUnion, hU, ite_false]
  exact Finset.subset_biUnion_of_mem id hC

private theorem cladeUnion_nonempty {ℓ : Y} {U : Finset (Finset Y)} (hU : IsSubpartition U) :
    (cladeUnion (SDAGNode.node ℓ U)).Nonempty := by
  by_cases h : U = ∅
  · simp [cladeUnion, h]
  · obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.2 h
    exact (hU.1 C hC).mono (subset_cladeUnion hC)

/-- A clade of a subpartition has fewer labels than the clade union. -/
private theorem card_lt_cladeUnion {ℓ : Y} {U : Finset (Finset Y)} (hU : IsSubpartition U)
    {C : Finset Y} (hC : C ∈ U) : C.card < (cladeUnion (SDAGNode.node ℓ U)).card := by
  have h1 : 1 < U.card := by
    have := Finset.card_pos.2 ⟨C, hC⟩
    have := hU.2.2
    omega
  obtain ⟨D, hD, hDC⟩ := Finset.exists_mem_ne h1 C
  have hdisj : Disjoint C D := hU.2.1 C hC D hD (Ne.symm hDC)
  have hsub : C ∪ D ⊆ cladeUnion (SDAGNode.node ℓ U) :=
    Finset.union_subset (subset_cladeUnion hC) (subset_cladeUnion hD)
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at this
  have := Finset.card_pos.2 (hU.1 D hD)
  omega

omit [DecidableEq Y] in
/-- A node other than `ρ` is reachable from the target of the edge leaving `ρ`. -/
private theorem reflTransGen_of_ua_edge {r v : SDAGNode Y}
    (hone : ∀ y, (SDAGNode.ua, y) ∈ E → y = r) (hv : Relation.ReflTransGen (Edge E) SDAGNode.ua v)
    (hvua : v ≠ SDAGNode.ua) :
    Relation.ReflTransGen (Edge E) r v := by
  rcases Relation.ReflTransGen.cases_head hv with rfl | ⟨d, hd, hdv⟩
  · exact absurd rfl hvua
  · exact hone d hd ▸ hdv

namespace IsHistorySDAG

variable (h : IsHistorySDAG V E)
include h

/-- Along an edge from a node other than `ρ`, the clade union shrinks strictly. -/
private theorem edge_cladeUnion {x y : SDAGNode Y} (hxy : (x, y) ∈ E) (hx : x ≠ SDAGNode.ua) :
    cladeUnion y ⊆ cladeUnion x ∧ (cladeUnion y).card < (cladeUnion x).card := by
  cases x with
  | ua => exact absurd rfl hx
  | node ℓ U =>
    have hy := h.descends ℓ U y hxy
    have hU := h.isSubpartition ℓ U (h.edge_mem _ hxy).1
    exact ⟨subset_cladeUnion hy, card_lt_cladeUnion hU hy⟩

private theorem ne_ua_of_reflTransGen {v w : SDAGNode Y}
    (hvw : Relation.ReflTransGen (Edge E) v w) (hv : v ≠ SDAGNode.ua) : w ≠ SDAGNode.ua := by
  induction hvw with
  | refl => exact hv
  | tail _ hzw _ => exact fun hw => h.not_mem_to_ua _ (hw ▸ hzw)

/-- Clade unions shrink along paths from a node other than `ρ`. -/
private theorem cladeUnion_subset_of_reflTransGen {v w : SDAGNode Y}
    (hvw : Relation.ReflTransGen (Edge E) v w) (hv : v ≠ SDAGNode.ua) :
    cladeUnion w ⊆ cladeUnion v := by
  induction hvw with
  | refl => exact le_rfl
  | tail hvz hzw ih =>
    exact (h.edge_cladeUnion hzw (h.ne_ua_of_reflTransGen hvz hv)).1.trans ih

/-- **History sDAGs are acyclic.** Let $(V, E)$ be a history sDAG. No node $v$ is reachable from
itself along a nonempty path of edges of $E$.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Lemma 5. -/
theorem not_transGen_self (v : SDAGNode Y) : ¬ Relation.TransGen (Edge E) v v := by
  have key : ∀ x y, Relation.TransGen (Edge E) x y → y ≠ SDAGNode.ua ∧
      (x ≠ SDAGNode.ua → (cladeUnion y).card < (cladeUnion x).card) := by
    intro x y hxy
    induction hxy with
    | single hxy =>
      exact ⟨fun hy => h.not_mem_to_ua _ (hy ▸ hxy), fun hx => (h.edge_cladeUnion hxy hx).2⟩
    | tail _ hzy ih =>
      refine ⟨fun hy => h.not_mem_to_ua _ (hy ▸ hzy), fun hx => ?_⟩
      exact (h.edge_cladeUnion hzy ih.1).2.trans (ih.2 hx)
  intro hv
  have := key v v hv
  exact lt_irrefl _ (this.2 this.1)

/-- **Leaf labels below a node.** Let $(V, E)$ be a history sDAG on a type $Y$ of labels and $v$ a
node of $V$ other than the universal ancestor $\rho$. For every label $\ell$, the leaf node
$(\ell, \emptyset)$ is reachable from $v$ exactly when $\ell$ is in the clade union
$\mathrm{CU}(v)$, which is $\{\ell'\}$ for $v = (\ell', \emptyset)$ and the union of the clades of
$v$ otherwise: the labels of the leaf nodes reachable from $v$ are exactly $\mathrm{CU}(v)$.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Lemma 3. -/
theorem mem_cladeUnion_iff {v : SDAGNode Y} (hv : v ∈ V) (hvua : v ≠ SDAGNode.ua) (ℓ : Y) :
    ℓ ∈ cladeUnion v ↔ Relation.ReflTransGen (Edge E) v (SDAGNode.node ℓ ∅) := by
  constructor
  · intro hℓ
    induction hn : (cladeUnion v).card using Nat.strong_induction_on generalizing v with
    | _ n ih =>
      cases v with
      | ua => exact absurd rfl hvua
      | node ℓ' U =>
        by_cases hU : U = ∅
        · subst hU
          have : ℓ = ℓ' := by simpa [cladeUnion] using hℓ
          subst this
          exact Relation.ReflTransGen.refl
        · simp only [cladeUnion, hU, ite_false, Finset.mem_biUnion, id] at hℓ
          obtain ⟨C, hC, hℓC⟩ := hℓ
          obtain ⟨w, hw, hwC⟩ := h.exists_descending ℓ' U hv C hC
          have hwV := (h.edge_mem _ hw).2
          have hwua : w ≠ SDAGNode.ua := fun hw' => h.not_mem_to_ua _ (hw' ▸ hw)
          have hlt := card_lt_cladeUnion (h.isSubpartition ℓ' U hv) hC (ℓ := ℓ')
          rw [hn] at hlt
          exact Relation.ReflTransGen.head hw
            (ih _ (hwC ▸ hlt) hwV hwua (hwC ▸ hℓC) rfl)
  · intro hreach
    have := h.cladeUnion_subset_of_reflTransGen hreach hvua
    exact this (by simp [cladeUnion])

/-- **Histories are the tree-shaped history sDAGs.** Let $(V, E)$ be a history sDAG. It is a
history, with exactly one child of the universal ancestor $\rho$ and exactly one edge descending
from each node-clade pair, exactly when every node has at most one parent (two edges with the same
target have the same source) and exactly one edge leaves $\rho$.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Lemma 4. -/
theorem isHistory_iff :
    IsHistory V E ↔
      Relator.LeftUnique (Edge E) ∧ (E.filter fun e => e.1 = SDAGNode.ua).card = 1 := by
  constructor
  · rintro ⟨-, hua, hpair⟩
    refine ⟨?_, hua⟩
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.1 hua
    have hone : ∀ y, (SDAGNode.ua, y) ∈ E → y = e₀.2 := by
      intro y hy
      have : (SDAGNode.ua, y) ∈ E.filter fun e => e.1 = SDAGNode.ua :=
        Finset.mem_filter.2 ⟨hy, rfl⟩
      rw [he₀, Finset.mem_singleton] at this
      rw [← this]
    have hmem : e₀ ∈ E.filter fun e => e.1 = SDAGNode.ua := by
      rw [he₀]
      exact Finset.mem_singleton_self e₀
    have he₀E : e₀ ∈ E := (Finset.mem_filter.1 hmem).1
    -- Uniqueness of the descending edge of a node-clade pair.
    have huniq : ∀ ℓ U, SDAGNode.node ℓ U ∈ V → ∀ w₁ w₂, (SDAGNode.node ℓ U, w₁) ∈ E →
        (SDAGNode.node ℓ U, w₂) ∈ E → cladeUnion w₁ = cladeUnion w₂ → w₁ = w₂ := by
      intro ℓ U hv w₁ w₂ h₁ h₂ heq
      have hC := h.descends ℓ U w₁ h₁
      have hcard := hpair ℓ U hv _ hC
      have m₁ : (SDAGNode.node ℓ U, w₁) ∈ E.filter
          fun e => e.1 = SDAGNode.node ℓ U ∧ cladeUnion e.2 = cladeUnion w₁ :=
        Finset.mem_filter.2 ⟨h₁, rfl, rfl⟩
      have m₂ : (SDAGNode.node ℓ U, w₂) ∈ E.filter
          fun e => e.1 = SDAGNode.node ℓ U ∧ cladeUnion e.2 = cladeUnion w₁ :=
        Finset.mem_filter.2 ⟨h₂, rfl, heq.symm⟩
      have := Finset.card_le_one.1 hcard.le _ m₁ _ m₂
      exact (Prod.mk.inj this).2
    -- Two parents of a node reachable from a common node other than `ρ` coincide.
    have key : ∀ n, ∀ u ∈ V, u ≠ SDAGNode.ua → (cladeUnion u).card = n → ∀ x y c,
        Relation.ReflTransGen (Edge E) u x → Relation.ReflTransGen (Edge E) u y →
        (x, c) ∈ E → (y, c) ∈ E → x = y := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro u hu hua' hn x y c hx hy hxc hyc
        have hcV := (h.edge_mem _ hxc).2
        have hcua : c ≠ SDAGNode.ua := fun hc => h.not_mem_to_ua _ (hc ▸ hxc)
        cases u with
        | ua => exact absurd rfl hua'
        | node ℓ U =>
          have hUpart := h.isSubpartition ℓ U hu
          have hcne : (cladeUnion c).Nonempty := by
            cases c with
            | ua => exact absurd rfl hcua
            | node ℓc Uc => exact cladeUnion_nonempty (h.isSubpartition ℓc Uc hcV)
          -- A child `d` of `u` from which `c` is reachable has the clade of `c` when `c` is a
          -- child of `u` too.
          have same_clade : ∀ d d', (SDAGNode.node ℓ U, d) ∈ E → (SDAGNode.node ℓ U, d') ∈ E →
              cladeUnion c ⊆ cladeUnion d → cladeUnion c ⊆ cladeUnion d' →
              cladeUnion d = cladeUnion d' := by
            intro d d' hd hd' hcd hcd'
            by_contra hne
            have hdisj := hUpart.2.1 _ (h.descends ℓ U d hd) _ (h.descends ℓ U d' hd') hne
            obtain ⟨a, ha⟩ := hcne
            exact Finset.disjoint_left.1 hdisj (hcd ha) (hcd' ha)
          rcases Relation.ReflTransGen.cases_head hx with rfl | ⟨c₁, hc₁, hc₁x⟩ <;>
            rcases Relation.ReflTransGen.cases_head hy with hyu | ⟨c₂, hc₂, hc₂y⟩
          · exact hyu
          · -- `x = u`: then `c` is a child of `u` and is reachable from the child `c₂`.
            have hc₂ua : c₂ ≠ SDAGNode.ua := fun h' => h.not_mem_to_ua _ (h' ▸ hc₂)
            have hcc₂ : cladeUnion c ⊆ cladeUnion c₂ :=
              h.cladeUnion_subset_of_reflTransGen (Relation.ReflTransGen.tail hc₂y hyc) hc₂ua
            have hcl := same_clade c c₂ hxc hc₂ le_rfl hcc₂
            have : c = c₂ := huniq ℓ U hu c c₂ hxc hc₂ hcl
            subst this
            exact absurd (Relation.TransGen.tail' hc₂y hyc) (h.not_transGen_self c)
          · subst hyu
            have hc₁ua : c₁ ≠ SDAGNode.ua := fun h' => h.not_mem_to_ua _ (h' ▸ hc₁)
            have hcc₁ : cladeUnion c ⊆ cladeUnion c₁ :=
              h.cladeUnion_subset_of_reflTransGen (Relation.ReflTransGen.tail hc₁x hxc) hc₁ua
            have hcl := same_clade c c₁ hyc hc₁ le_rfl hcc₁
            have : c = c₁ := huniq ℓ U hu c c₁ hyc hc₁ hcl
            subst this
            exact absurd (Relation.TransGen.tail' hc₁x hxc) (h.not_transGen_self c)
          · have hc₁ua : c₁ ≠ SDAGNode.ua := fun h' => h.not_mem_to_ua _ (h' ▸ hc₁)
            have hc₂ua : c₂ ≠ SDAGNode.ua := fun h' => h.not_mem_to_ua _ (h' ▸ hc₂)
            have hcc₁ : cladeUnion c ⊆ cladeUnion c₁ :=
              h.cladeUnion_subset_of_reflTransGen (Relation.ReflTransGen.tail hc₁x hxc) hc₁ua
            have hcc₂ : cladeUnion c ⊆ cladeUnion c₂ :=
              h.cladeUnion_subset_of_reflTransGen (Relation.ReflTransGen.tail hc₂y hyc) hc₂ua
            have : c₁ = c₂ := huniq ℓ U hu c₁ c₂ hc₁ hc₂ (same_clade c₁ c₂ hc₁ hc₂ hcc₁ hcc₂)
            subst this
            have hlt := (h.edge_cladeUnion hc₁ hua').2
            rw [hn] at hlt
            exact ih _ hlt c₁ (h.edge_mem _ hc₁).2 hc₁ua rfl x y c hc₁x hc₂y hxc hyc
    intro a b c hac hbc
    have hrV : e₀.2 ∈ V := (h.edge_mem _ he₀E).2
    have hrua : e₀.2 ≠ SDAGNode.ua := fun h' => h.not_mem_to_ua e₀.1 (by
      rw [← h']; exact he₀E)
    by_cases ha : a = SDAGNode.ua <;> by_cases hb : b = SDAGNode.ua
    · rw [ha, hb]
    · subst ha
      have hc : c = e₀.2 := hone c hac
      subst hc
      have hbr := reflTransGen_of_ua_edge hone (h.reachable b (h.edge_mem _ hbc).1) hb
      exact absurd (Relation.TransGen.tail' hbr hbc) (h.not_transGen_self _)
    · subst hb
      have hc : c = e₀.2 := hone c hbc
      subst hc
      have har := reflTransGen_of_ua_edge hone (h.reachable a (h.edge_mem _ hac).1) ha
      exact absurd (Relation.TransGen.tail' har hac) (h.not_transGen_self _)
    · exact key _ e₀.2 hrV hrua rfl a b c
        (reflTransGen_of_ua_edge hone (h.reachable a (h.edge_mem _ hac).1) ha)
        (reflTransGen_of_ua_edge hone (h.reachable b (h.edge_mem _ hbc).1) hb) hac hbc
  · rintro ⟨ht, hua⟩
    refine ⟨h, hua, fun ℓ U hv C hC => ?_⟩
    obtain ⟨w, hw, hwC⟩ := h.exists_descending ℓ U hv C hC
    refine Finset.card_eq_one.2 ⟨(SDAGNode.node ℓ U, w), Finset.ext fun e => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he, he1, he2⟩
      obtain ⟨e1, w'⟩ := e
      simp only at he1 he2
      subst he1
      congr 1
      -- Two edges descending from the same node-clade pair coincide.
      obtain ⟨ℓ', hℓ'⟩ := (h.isSubpartition ℓ U hv).1 C hC
      have hwV := (h.edge_mem _ hw).2
      have hw'V := (h.edge_mem _ he).2
      have hwua : w ≠ SDAGNode.ua := fun h' => h.not_mem_to_ua _ (h' ▸ hw)
      have hw'ua : w' ≠ SDAGNode.ua := fun h' => h.not_mem_to_ua _ (h' ▸ he)
      have r₁ := (h.mem_cladeUnion_iff hw'V hw'ua ℓ').1 (he2 ▸ hℓ')
      have r₂ := (h.mem_cladeUnion_iff hwV hwua ℓ').1 (hwC ▸ hℓ')
      by_contra hne
      -- Two nodes from which a common node is reachable are comparable.
      have htot : Relation.ReflTransGen (Edge E) w' w ∨ Relation.ReflTransGen (Edge E) w w' :=
        ((Relation.ReflTransGen.total_of_right_unique ht.flip (Relation.reflTransGen_swap.2 r₁)
          (Relation.reflTransGen_swap.2 r₂)).imp Relation.reflTransGen_swap.1
          Relation.reflTransGen_swap.1).symm
      rcases htot with h₁₂ | h₂₁
      · rcases Relation.ReflTransGen.cases_tail h₁₂ with h' | ⟨p, hp, hpw⟩
        · exact hne h'.symm
        · have : p = SDAGNode.node ℓ U := ht hpw hw
          subst this
          exact h.not_transGen_self _ (Relation.TransGen.head' he hp)
      · rcases Relation.ReflTransGen.cases_tail h₂₁ with h' | ⟨p, hp, hpw⟩
        · exact hne h'
        · have : p = SDAGNode.node ℓ U := ht hpw he
          subst this
          exact h.not_transGen_self _ (Relation.TransGen.head' hw hp)
    · rintro rfl
      exact ⟨hw, rfl, hwC⟩

end IsHistorySDAG

/-! ### Unions -/

/-- **Unions of history sDAGs.** For a type $Y$ of labels, the graph union
$(V \cup V', E \cup E')$ of two history sDAGs $(V, E)$ and $(V', E')$ on $Y$ is a history sDAG.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Lemma 6. -/
theorem IsHistorySDAG.union {V' : Finset (SDAGNode Y)} {E' : Finset (SDAGNode Y × SDAGNode Y)}
    (h : IsHistorySDAG V E) (h' : IsHistorySDAG V' E') : IsHistorySDAG (V ∪ V') (E ∪ E') where
  ua_mem := Finset.mem_union_left _ h.ua_mem
  isSubpartition ℓ U hv := (Finset.mem_union.1 hv).elim (h.isSubpartition ℓ U)
    (h'.isSubpartition ℓ U)
  edge_mem e he := (Finset.mem_union.1 he).elim
    (fun he => ⟨Finset.mem_union_left _ (h.edge_mem e he).1,
      Finset.mem_union_left _ (h.edge_mem e he).2⟩)
    (fun he => ⟨Finset.mem_union_right _ (h'.edge_mem e he).1,
      Finset.mem_union_right _ (h'.edge_mem e he).2⟩)
  reachable v hv := (Finset.mem_union.1 hv).elim
    (fun hv => Relation.ReflTransGen.mono (fun _ _ hab => Finset.mem_union_left _ hab) _ _
      (h.reachable v hv))
    (fun hv => Relation.ReflTransGen.mono (fun _ _ hab => Finset.mem_union_right _ hab) _ _
      (h'.reachable v hv))
  not_mem_to_ua v hv := (Finset.mem_union.1 hv).elim (h.not_mem_to_ua v) (h'.not_mem_to_ua v)
  descends ℓ U w hw := (Finset.mem_union.1 hw).elim (h.descends ℓ U w) (h'.descends ℓ U w)
  exists_descending ℓ U hv C hC := (Finset.mem_union.1 hv).elim
    (fun hv => (h.exists_descending ℓ U hv C hC).imp fun _ hw =>
      ⟨Finset.mem_union_left _ hw.1, hw.2⟩)
    (fun hv => (h'.exists_descending ℓ U hv C hC).imp fun _ hw =>
      ⟨Finset.mem_union_right _ hw.1, hw.2⟩)

/-- **The history sDAG of a collection of history sDAGs.** For a type $Y$ of labels and a finite
collection $T$ of history sDAGs $(V_t, E_t)$ on $Y$, the graph
$(\{\rho\} \cup \bigcup_{t \in T} V_t, \bigcup_{t \in T} E_t)$ constructed from $T$ is a history
sDAG.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Lemma 6 and Definition 6, which the source states for a collection
of histories. -/
theorem isHistorySDAG_sdagOf
    {T : Finset (Finset (SDAGNode Y) × Finset (SDAGNode Y × SDAGNode Y))}
    (hT : ∀ t ∈ T, IsHistorySDAG t.1 t.2) : IsHistorySDAG (sdagOf T).1 (sdagOf T).2 where
  ua_mem := Finset.mem_insert_self _ _
  isSubpartition ℓ U hv := by
    rcases Finset.mem_insert.1 hv with hv | hv
    · cases hv
    · obtain ⟨t, ht, hvt⟩ := Finset.mem_biUnion.1 hv
      exact (hT t ht).isSubpartition ℓ U hvt
  edge_mem e he := by
    obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.1 he
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨t, ht, ((hT t ht).edge_mem e het).1⟩),
      Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨t, ht, ((hT t ht).edge_mem e het).2⟩)⟩
  reachable v hv := by
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact Relation.ReflTransGen.refl
    · obtain ⟨t, ht, hvt⟩ := Finset.mem_biUnion.1 hv
      exact Relation.ReflTransGen.mono (fun _ _ hab => Finset.mem_biUnion.2 ⟨t, ht, hab⟩) _ _
        ((hT t ht).reachable v hvt)
  not_mem_to_ua v hv := by
    obtain ⟨t, ht, hvt⟩ := Finset.mem_biUnion.1 hv
    exact (hT t ht).not_mem_to_ua v hvt
  descends ℓ U w hw := by
    obtain ⟨t, ht, hwt⟩ := Finset.mem_biUnion.1 hw
    exact (hT t ht).descends ℓ U w hwt
  exists_descending ℓ U hv C hC := by
    rcases Finset.mem_insert.1 hv with hv | hv
    · cases hv
    · obtain ⟨t, ht, hvt⟩ := Finset.mem_biUnion.1 hv
      exact ((hT t ht).exists_descending ℓ U hvt C hC).imp fun _ hw =>
        ⟨Finset.mem_biUnion.2 ⟨t, ht, hw.1⟩, hw.2⟩

/-- **A collection of histories lies in its history sDAG.** For a type $Y$ of labels and a finite
collection $T$ of histories on $Y$, every member of $T$ is a history in the history sDAG
constructed from $T$, the graph union of the members of $T$ together with the universal ancestor
$\rho$: $T \subseteq D(T)$.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, the proof of Corollary 1.1 and the section History sDAG completion,
after Definition 19, which state the inclusion $T \subseteq D(T)$, with Definitions 6 and 7 (the
collection $D(T)$). -/
theorem subset_containedHistories
    {T : Finset (Finset (SDAGNode Y) × Finset (SDAGNode Y × SDAGNode Y))}
    (hT : ∀ t ∈ T, IsHistory t.1 t.2) : T ⊆ containedHistories T := by
  intro t ht
  refine mem_historiesIn.2 ⟨fun v hv => ?_, fun e he => ?_, hT t ht⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨t, ht, hv⟩)
  · exact Finset.mem_biUnion.2 ⟨t, ht, he⟩

/-! ### Every edge lies in a history -/

/-- A choice of child for every node-clade pair. -/
private def IsChoice (V : Finset (SDAGNode Y)) (E : Finset (SDAGNode Y × SDAGNode Y))
    (σ : SDAGNode Y → Finset Y → SDAGNode Y) : Prop :=
  ∀ ℓ U, SDAGNode.node ℓ U ∈ V → ∀ C ∈ U,
    (SDAGNode.node ℓ U, σ (SDAGNode.node ℓ U) C) ∈ E ∧ cladeUnion (σ (SDAGNode.node ℓ U) C) = C

/-- The selected edges: the edge from `ρ` to `r`, and the edges from each node to its chosen
children. -/
private def Sel (E : Finset (SDAGNode Y × SDAGNode Y)) (r : SDAGNode Y)
    (σ : SDAGNode Y → Finset Y → SDAGNode Y) (x y : SDAGNode Y) : Prop :=
  (x, y) ∈ E ∧ (x = SDAGNode.ua ∧ y = r ∨ ∃ ℓ U, x = SDAGNode.node ℓ U ∧ ∃ C ∈ U, y = σ x C)

/-- The nodes and edges reached from `ρ` along selected edges. -/
private noncomputable def selGraph (V : Finset (SDAGNode Y)) (E : Finset (SDAGNode Y × SDAGNode Y))
    (r : SDAGNode Y) (σ : SDAGNode Y → Finset Y → SDAGNode Y) :
    Finset (SDAGNode Y) × Finset (SDAGNode Y × SDAGNode Y) := by
  classical
  exact (V.filter fun v => Relation.ReflTransGen (Sel E r σ) SDAGNode.ua v,
    E.filter fun e => Sel E r σ e.1 e.2 ∧ Relation.ReflTransGen (Sel E r σ) SDAGNode.ua e.1)

namespace IsHistorySDAG

variable (h : IsHistorySDAG V E)
include h

private theorem exists_isChoice : ∃ σ, IsChoice V E σ := by
  classical
  refine ⟨fun v C => if hv : ∃ w, (v, w) ∈ E ∧ cladeUnion w = C then hv.choose else SDAGNode.ua,
    fun ℓ U hv C hC => ?_⟩
  have hex := h.exists_descending ℓ U hv C hC
  dsimp only
  rw [dite_eq_left hex]
  exact hex.choose_spec

private theorem mem_of_reflTransGen_sel {r : SDAGNode Y} {σ : SDAGNode Y → Finset Y → SDAGNode Y}
    {v : SDAGNode Y} (hv : Relation.ReflTransGen (Sel E r σ) SDAGNode.ua v) : v ∈ V := by
  induction hv with
  | refl => exact h.ua_mem
  | tail _ hzv _ => exact (h.edge_mem _ hzv.1).2

/-- The selected graph is a history. -/
private theorem isHistory_selGraph {r : SDAGNode Y} {σ : SDAGNode Y → Finset Y → SDAGNode Y}
    (hr : (SDAGNode.ua, r) ∈ E) (hσ : IsChoice V E σ) :
    IsHistory (selGraph V E r σ).1 (selGraph V E r σ).2 := by
  classical
  have memV : ∀ v, v ∈ (selGraph V E r σ).1 ↔
      v ∈ V ∧ Relation.ReflTransGen (Sel E r σ) SDAGNode.ua v := by
    intro v
    simp only [selGraph]
    rw [Finset.mem_filter]
  have memE : ∀ e, e ∈ (selGraph V E r σ).2 ↔
      e ∈ E ∧ Sel E r σ e.1 e.2 ∧ Relation.ReflTransGen (Sel E r σ) SDAGNode.ua e.1 := by
    intro e
    simp only [selGraph]
    rw [Finset.mem_filter]
  have subE : ∀ e ∈ (selGraph V E r σ).2, e ∈ E := fun e he => ((memE e).1 he).1
  -- The selected edge from a node of the selected graph to its chosen child.
  have sel_choice : ∀ ℓ U, SDAGNode.node ℓ U ∈ (selGraph V E r σ).1 → ∀ C ∈ U,
      (SDAGNode.node ℓ U, σ (SDAGNode.node ℓ U) C) ∈ (selGraph V E r σ).2 := by
    intro ℓ U hv C hC
    obtain ⟨hvV, hvr⟩ := (memV _).1 hv
    have hE := (hσ ℓ U hvV C hC).1
    exact (memE _).2 ⟨hE, ⟨hE, Or.inr ⟨ℓ, U, rfl, C, hC, rfl⟩⟩, hvr⟩
  have reach_sel : ∀ v, Relation.ReflTransGen (Sel E r σ) SDAGNode.ua v →
      Relation.ReflTransGen (Edge (selGraph V E r σ).2) SDAGNode.ua v := by
    intro v hreach
    induction hreach with
    | refl => exact Relation.ReflTransGen.refl
    | tail hz hzv ih => exact Relation.ReflTransGen.tail ih ((memE _).2 ⟨hzv.1, hzv, hz⟩)
  have hsdag : IsHistorySDAG (selGraph V E r σ).1 (selGraph V E r σ).2 :=
    { ua_mem := (memV _).2 ⟨h.ua_mem, Relation.ReflTransGen.refl⟩
      isSubpartition := fun ℓ U hv => h.isSubpartition ℓ U ((memV _).1 hv).1
      edge_mem := fun e he => by
        obtain ⟨heE, hsel, hreach⟩ := (memE e).1 he
        exact ⟨(memV _).2 ⟨(h.edge_mem e heE).1, hreach⟩,
          (memV _).2 ⟨(h.edge_mem e heE).2, Relation.ReflTransGen.tail hreach hsel⟩⟩
      reachable := fun v hv => reach_sel v ((memV v).1 hv).2
      not_mem_to_ua := fun v hv => h.not_mem_to_ua v (subE _ hv)
      descends := fun ℓ U w hw => h.descends ℓ U w (subE _ hw)
      exists_descending := fun ℓ U hv C hC =>
        ⟨_, sel_choice ℓ U hv C hC, (hσ ℓ U ((memV _).1 hv).1 C hC).2⟩ }
  refine ⟨hsdag, ?_, fun ℓ U hv C hC => ?_⟩
  · refine Finset.card_eq_one.2 ⟨(SDAGNode.ua, r), Finset.ext fun e => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he, he1⟩
      obtain ⟨-, ⟨-, hsel⟩, -⟩ := (memE e).1 he
      obtain ⟨e1, e2⟩ := e
      simp only at he1 hsel ⊢
      subst he1
      rcases hsel with ⟨-, rfl⟩ | ⟨ℓ, U, hx, -⟩
      · rfl
      · cases hx
    · rintro rfl
      exact ⟨(memE _).2 ⟨hr, ⟨hr, Or.inl ⟨rfl, rfl⟩⟩, Relation.ReflTransGen.refl⟩, rfl⟩
  · have hvV := ((memV _).1 hv).1
    refine Finset.card_eq_one.2 ⟨(SDAGNode.node ℓ U, σ (SDAGNode.node ℓ U) C),
      Finset.ext fun e => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he, he1, he2⟩
      obtain ⟨-, ⟨-, hsel⟩, -⟩ := (memE e).1 he
      obtain ⟨e1, e2⟩ := e
      simp only at he1 he2 hsel ⊢
      subst he1
      rcases hsel with ⟨hx, -⟩ | ⟨ℓ', U', hx, C', hC', rfl⟩
      · cases hx
      · cases hx
        rw [(hσ ℓ U hvV C' hC').2] at he2
        rw [he2]
    · rintro rfl
      exact ⟨sel_choice ℓ U hv C hC, rfl, (hσ ℓ U hvV C hC).2⟩

/-- Changing the chosen child of one pair keeps a node reachable along selected edges. -/
private theorem reflTransGen_sel_update {r : SDAGNode Y} {σ : SDAGNode Y → Finset Y → SDAGNode Y}
    {x w u : SDAGNode Y} {D : Finset Y} (hu : Relation.ReflTransGen (Sel E r σ) u x) :
    Relation.ReflTransGen (Sel E r fun v C => if v = x ∧ C = D then w else σ v C) u x := by
  induction hu using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | head hab hbx ih =>
    rename_i a b
    refine Relation.ReflTransGen.head ⟨hab.1, ?_⟩ ih
    rcases hab.2 with hua | ⟨ℓ, U, ha, C, hC, hb⟩
    · exact Or.inl hua
    · refine Or.inr ⟨ℓ, U, ha, C, hC, ?_⟩
      by_cases hc : a = x ∧ C = D
      · exfalso
        obtain ⟨rfl, -⟩ := hc
        have hpath : Relation.ReflTransGen (Edge E) b a :=
          Relation.ReflTransGen.mono (fun _ _ hs => hs.1) _ _ hbx
        exact h.not_transGen_self a (Relation.TransGen.head' hab.1 hpath)
      · simp only [hc, ↓reduceIte]
        exact hb

/-- Every node other than `ρ` reached from `ρ` lies on the selected path of some choice. -/
private theorem exists_sel_of_transGen {v : SDAGNode Y}
    (hv : Relation.TransGen (Edge E) SDAGNode.ua v) :
    ∃ r σ, (SDAGNode.ua, r) ∈ E ∧ IsChoice V E σ ∧
      Relation.ReflTransGen (Sel E r σ) SDAGNode.ua v := by
  classical
  induction hv with
  | single hab =>
    obtain ⟨σ, hσ⟩ := h.exists_isChoice
    exact ⟨_, σ, hab, hσ, Relation.ReflTransGen.single ⟨hab, Or.inl ⟨rfl, rfl⟩⟩⟩
  | tail hax hxw ih =>
    rename_i x w
    obtain ⟨r, σ, hr, hσ, hreach⟩ := ih
    have hxua : x ≠ SDAGNode.ua := fun hx => h.not_transGen_self _ (hx ▸ hax)
    cases x with
    | ua => exact absurd rfl hxua
    | node ℓ U =>
      have hC := h.descends ℓ U w hxw
      refine ⟨r, fun v C => if v = SDAGNode.node ℓ U ∧ C = cladeUnion w then w else σ v C, hr,
        fun ℓ' U' hv' C' hC' => ?_, ?_⟩
      · by_cases hc : SDAGNode.node ℓ' U' = SDAGNode.node ℓ U ∧ C' = cladeUnion w
        · dsimp only
          rw [ite_eq_left hc]
          obtain ⟨h1, rfl⟩ := hc
          rw [h1]
          exact ⟨hxw, rfl⟩
        · dsimp only
          rw [ite_eq_right hc]
          exact hσ ℓ' U' hv' C' hC'
      · exact Relation.ReflTransGen.tail (h.reflTransGen_sel_update hreach)
          ⟨hxw, Or.inr ⟨ℓ, U, rfl, cladeUnion w, hC, by simp⟩⟩

/-- **Every edge lies in a history.** Let $(V, E)$ be a history sDAG. Every edge of $E$ is an edge
of some history in $(V, E)$.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, the first part of the proof of Lemma 8 in Appendix A. -/
theorem exists_mem_historiesIn {e : SDAGNode Y × SDAGNode Y} (he : e ∈ E) :
    ∃ t ∈ historiesIn V E, e ∈ t.2 := by
  classical
  obtain ⟨a, b⟩ := e
  -- A selection containing the edge `(a, b)`.
  obtain ⟨r, σ, hr, hσ, hab⟩ : ∃ r σ, (SDAGNode.ua, r) ∈ E ∧ IsChoice V E σ ∧
      Relation.ReflTransGen (Sel E r σ) SDAGNode.ua a ∧ Sel E r σ a b := by
    cases a with
    | ua =>
      obtain ⟨σ, hσ⟩ := h.exists_isChoice
      exact ⟨b, σ, he, hσ, Relation.ReflTransGen.refl, he, Or.inl ⟨rfl, rfl⟩⟩
    | node ℓ U =>
      have haua : SDAGNode.node ℓ U ≠ SDAGNode.ua := fun h' => by cases h'
      have hreach := h.reachable _ (h.edge_mem _ he).1
      have htrans : Relation.TransGen (Edge E) SDAGNode.ua (SDAGNode.node ℓ U) := by
        rcases Relation.ReflTransGen.cases_head hreach with h' | ⟨d, hd, hdv⟩
        · exact absurd h'.symm haua
        · exact Relation.TransGen.head' hd hdv
      obtain ⟨r, σ, hr, hσ, hreach'⟩ := h.exists_sel_of_transGen htrans
      have hC := h.descends ℓ U b he
      refine ⟨r, fun v C => if v = SDAGNode.node ℓ U ∧ C = cladeUnion b then b else σ v C, hr,
        fun ℓ' U' hv' C' hC' => ?_, h.reflTransGen_sel_update hreach',
        he, Or.inr ⟨ℓ, U, rfl, cladeUnion b, hC, by simp⟩⟩
      by_cases hc : SDAGNode.node ℓ' U' = SDAGNode.node ℓ U ∧ C' = cladeUnion b
      · dsimp only
        rw [ite_eq_left hc]
        obtain ⟨h1, rfl⟩ := hc
        rw [h1]
        exact ⟨he, rfl⟩
      · dsimp only
        rw [ite_eq_right hc]
        exact hσ ℓ' U' hv' C' hC'
  refine ⟨selGraph V E r σ, mem_historiesIn.2 ⟨?_, ?_, h.isHistory_selGraph hr hσ⟩, ?_⟩
  · intro v hv
    simp only [selGraph, Finset.mem_filter] at hv
    exact hv.1
  · intro e he
    simp only [selGraph, Finset.mem_filter] at he
    exact he.1
  · simp only [selGraph, Finset.mem_filter]
    exact ⟨hab.2.1, hab.2, hab.1⟩

/-- **A history sDAG is determined by its histories.** Let $(V, E)$ be a history sDAG on a type $Y$
of labels. The history sDAG constructed from the finite set of the histories in $(V, E)$, the graph
union of these histories together with the universal ancestor $\rho$, is $(V, E)$.

Source: W. Dumm, M. Barker, W. Howard-Snyder, W. S. DeWitt III and F. A. Matsen IV, *Representing
and extending ensembles of parsimonious evolutionary histories with a directed acyclic graph*,
J. Math. Biol. 87 (2023), 75, Lemma 8. -/
theorem sdagOf_historiesIn : sdagOf (historiesIn V E) = (V, E) := by
  have hsub : ∀ t ∈ historiesIn V E, t.1 ⊆ V ∧ t.2 ⊆ E := fun t ht =>
    ⟨(mem_historiesIn.1 ht).1, (mem_historiesIn.1 ht).2.1⟩
  have hedges : (historiesIn V E).biUnion Prod.snd = E := by
    ext e
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨t, ht, het⟩
      exact (hsub t ht).2 het
    · intro he
      exact h.exists_mem_historiesIn he
  refine Prod.ext ?_ hedges
  ext v
  simp only [sdagOf, Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · rintro (rfl | ⟨t, ht, hvt⟩)
    · exact h.ua_mem
    · exact (hsub t ht).1 hvt
  · intro hv
    by_cases hvua : v = SDAGNode.ua
    · exact Or.inl hvua
    · right
      rcases Relation.ReflTransGen.cases_tail (h.reachable v hv) with h' | ⟨p, -, hpv⟩
      · exact absurd h' hvua
      · obtain ⟨t, ht, het⟩ := h.exists_mem_historiesIn hpv
        exact ⟨t, ht, ((mem_historiesIn.1 ht).2.2.1.edge_mem _ het).2⟩

end IsHistorySDAG

end Basic

end Cslib.Bioinformatics.Phylogenetics.HistorySubpartitionDAG
