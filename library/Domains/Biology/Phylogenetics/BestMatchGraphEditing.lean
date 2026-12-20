/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.AhoTreeCharacterization

/-!
# Best match graph editing by unsatisfiable relations

A best match graph is the coloured digraph that a rooted phylogenetic tree with coloured leaves
induces on its leaves: genes, coloured by their species, with an arc from a gene $x$ to each gene
$y$ of another species to which $x$ is most closely related among the genes of that species. The
source edits a coloured digraph into a best match graph top-down: it chooses the partition of the
genes below the root of the tree, applies the arc edits that every tree with that root partition
requires, and recurses into the blocks.

This module defines the objects of that approach. Trees are hierarchies (cluster systems), and
best match graphs are `WantedExt.Biology.AhoTreeCharacterizationWanted.bestMatchGraph`.

* `treeEditSet`: the pairs at which a digraph and the best match graph of a tree differ.
* `HasRootPartition`: the trees whose root's children have prescribed leaf sets.
* `unsatisfiableRelations` and `urCost`: the pairs in the edit set of every tree with a given
  root partition, and their number.
* `forcedEdits`: the pairs in the edit set of every tree.
* `TopDownRun`: the runs of the recursive top-down editing procedure.
* `ConsistentChoice`: the two rules for choosing partitions under which the procedure leaves best
  match graphs unchanged.

Each definition other than `TopDownRun` comes with a lemma that unfolds it: `mem_treeEditSet`,
`hasRootPartition_iff`, `mem_unsatisfiableRelations`, `urCost_def`, `mem_forcedEdits` and
`consistentChoice_iff`.

## Implementation notes

Vertices are the elements of a finite type `α`, and digraphs are `Digraph α`. Each definition also
takes a finite vertex set `W` and looks only at pairs of vertices of `W`; this stands for the
induced subgraph on `W` of the source. The chosen partitions are `Finpartition`s. The
unsatisfiable relations and the UR-cost take any family of blocks, such as the family of the
vertex sets of the connected components of an Aho graph.

The runs form an inductive relation rather than a function, since the source leaves the choice of
each partition open. A step toggles pairs of vertices of its own vertex set only, and the run on
each block starts from the digraph after the step's edits; the digraph a step ends with has, for
two vertices of a common block, the arcs that the run on that block ends with, and for the other
pairs the arcs after the step's edits. The source's Algorithm 2 instead edits one digraph in
place and recurses into the blocks one after another.

## References

* [D. Schaller, M. Geiß, M. Hellmuth and P. F. Stadler, *Heuristic algorithms for best match graph
  editing*][schaller2021heuristic]
-/

public section

namespace Domains.Biology.Phylogenetics.BestMatchGraphEditing

open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.AhoTreeCharacterizationWanted
open scoped symmDiff

/-- **Edit set of a tree.** Let $G$ be a digraph on a finite set $\alpha$, $\sigma$ a colouring of
$\alpha$, $V \subseteq \alpha$ a set of vertices and $H$ a family of subsets of $\alpha$; a rooted
phylogenetic tree with leaf set $V$ is represented by its family of clusters, a hierarchy on $V$.
The edit set $U(G, H)$ is the set of ordered pairs $(x, y)$ of vertices of $V$ that are an arc of
exactly one of $G$ and the best match graph of $H$. In that graph $(x, y)$ is an arc exactly when
$\sigma(x) \neq \sigma(y)$ and, for every vertex $y'$ with $\sigma(y') = \sigma(y)$, every vertex
lying in all members of $H$ that contain $x$ and $y$ also lies in all members of $H$ that contain
$x$ and $y'$.

Source: introduced here, for the edit set of a tree of [D. Schaller, M. Geiß, M. Hellmuth and
P. F. Stadler, *Heuristic algorithms for best match graph editing*
(§5, Eq. (1))][schaller2021heuristic], which is defined there for a digraph with vertex set $V$
and a phylogenetic tree with leaf set $V$. -/
noncomputable def treeEditSet {α : Type*} [Fintype α] [DecidableEq α] {S : Type*}
    (G : Digraph α) (σ : α → S) (V : Finset α) (H : Finset (Finset α)) : Finset (α × α) := by
  classical
  exact (V ×ˢ V).filter fun p => ¬ (G.Adj p.1 p.2 ↔ (bestMatchGraph H σ).Adj p.1 p.2)

-- Unfolds membership in `treeEditSet`.
@[simp] theorem mem_treeEditSet {α : Type*} [Fintype α] [DecidableEq α] {S : Type*}
    {G : Digraph α} {σ : α → S} {V : Finset α} {H : Finset (Finset α)} {p : α × α} :
    p ∈ treeEditSet G σ V H ↔
      p.1 ∈ V ∧ p.2 ∈ V ∧ ¬ (G.Adj p.1 p.2 ↔ (bestMatchGraph H σ).Adj p.1 p.2) := by
  rw [treeEditSet]
  simp [and_assoc]

/-- **Trees with a given root partition.** Let $V$ be a finite set and $\mathscr V$ and $H$ families
of finite sets. Then $H$ has root partition $\mathscr V$ on $V$ when $H$ is a hierarchy on $V$ (a
family of nonempty subsets of $V$ containing $V$ and every singleton $\{x\}$ with $x \in V$, any two
of which are nested or disjoint) and the members of $\mathscr V$ are exactly the members
$C \neq V$ of $H$ such that every member of $H$ containing $C$ is $C$ or $V$.

Source: introduced here, for the set of trees $\mathscr T(\mathscr V)$ of [D. Schaller, M. Geiß,
M. Hellmuth and P. F. Stadler, *Heuristic algorithms for best match graph editing*
(§5, Definition 8)][schaller2021heuristic], the phylogenetic trees with leaf set $V$ whose root's
children have leaf sets exactly $V_1, \dots, V_k$, which is defined there for a partition
$\mathscr V = \{V_1, \dots, V_k\}$ of $V$ with $k \ge 2$; a tree is represented here by its family
of clusters, a hierarchy on $V$. -/
def HasRootPartition {α : Type*} (V : Finset α) (𝒱 H : Finset (Finset α)) : Prop :=
  IsHierarchy V H ∧ ∀ C, C ∈ 𝒱 ↔ C ∈ H ∧ C ≠ V ∧ ∀ D ∈ H, C ⊆ D → D = C ∨ D = V

-- Unfolds `HasRootPartition`.
theorem hasRootPartition_iff {α : Type*} {V : Finset α} {𝒱 H : Finset (Finset α)} :
    HasRootPartition V 𝒱 H ↔
      IsHierarchy V H ∧ ∀ C, C ∈ 𝒱 ↔ C ∈ H ∧ C ≠ V ∧ ∀ D ∈ H, C ⊆ D → D = C ∨ D = V :=
  Iff.rfl

/-- **Unsatisfiable relations of a partition.** Let $G$ be a digraph on a finite set $\alpha$,
$\sigma$ a colouring of $\alpha$, $V \subseteq \alpha$ a set of vertices and $\mathscr V$ a family
of subsets of $V$. The unsatisfiable relations $U(G, \mathscr V)$ are the ordered pairs of vertices
of $V$ that lie in the edit set of every tree with root partition $\mathscr V$ on $V$: the arcs of
$G$ that are arcs of the best match graph of none of these trees, and the other pairs that are
arcs of the best match graphs of all of them. When no tree has root partition $\mathscr V$ on $V$,
every ordered pair of vertices of $V$ belongs to it.

Source: introduced here, for the unsatisfiable relations of [D. Schaller, M. Geiß, M. Hellmuth and
P. F. Stadler, *Heuristic algorithms for best match graph editing*
(§5, Definition 8)][schaller2021heuristic], which are defined there for a properly coloured
digraph with vertex set $V$ and a partition of $V$ into at least two blocks. -/
noncomputable def unsatisfiableRelations {α : Type*} [Fintype α] [DecidableEq α] {S : Type*}
    (G : Digraph α) (σ : α → S) (V : Finset α) (𝒱 : Finset (Finset α)) : Finset (α × α) := by
  classical
  exact (V ×ˢ V).filter fun p => ∀ H, HasRootPartition V 𝒱 H → p ∈ treeEditSet G σ V H

-- Unfolds membership in `unsatisfiableRelations`.
@[simp] theorem mem_unsatisfiableRelations {α : Type*} [Fintype α] [DecidableEq α] {S : Type*}
    {G : Digraph α} {σ : α → S} {V : Finset α} {𝒱 : Finset (Finset α)} {p : α × α} :
    p ∈ unsatisfiableRelations G σ V 𝒱 ↔
      p.1 ∈ V ∧ p.2 ∈ V ∧ ∀ H, HasRootPartition V 𝒱 H → p ∈ treeEditSet G σ V H := by
  rw [unsatisfiableRelations]
  simp [and_assoc]

/-- **UR-cost of a partition.** For a digraph $G$ on a finite set $\alpha$, a colouring $\sigma$ of
$\alpha$, a set $V \subseteq \alpha$ of vertices and a family $\mathscr V$ of subsets of $V$, the
UR-cost $c(G, \mathscr V)$ is the number of unsatisfiable relations $U(G, \mathscr V)$: the number
of ordered pairs of vertices of $V$ that lie in the edit set of every tree with root partition
$\mathscr V$ on $V$.

Source: introduced here, for the UR-cost of [D. Schaller, M. Geiß, M. Hellmuth and P. F. Stadler,
*Heuristic algorithms for best match graph editing* (§5, Definition 8)][schaller2021heuristic],
which is defined there for a properly coloured digraph with vertex set $V$ and a partition of
$V$ into at least two blocks. -/
noncomputable def urCost {α : Type*} [Fintype α] [DecidableEq α] {S : Type*}
    (G : Digraph α) (σ : α → S) (V : Finset α) (𝒱 : Finset (Finset α)) : ℕ :=
  (unsatisfiableRelations G σ V 𝒱).card

-- Unfolds `urCost`.
theorem urCost_def {α : Type*} [Fintype α] [DecidableEq α] {S : Type*}
    (G : Digraph α) (σ : α → S) (V : Finset α) (𝒱 : Finset (Finset α)) :
    urCost G σ V 𝒱 = (unsatisfiableRelations G σ V 𝒱).card := by
  rw [urCost]

/-- **Edits forced by every tree.** For a digraph $G$ on a finite set $\alpha$, a colouring $\sigma$
of $\alpha$ and a set $V \subseteq \alpha$ of vertices, $U^*(G)$ is the set of ordered pairs of
vertices of $V$ that lie in the edit set of every hierarchy on $V$, that is, of every rooted
phylogenetic tree with leaf set $V$, represented by its clusters. It is empty when $V$ is empty.

Source: introduced here, for the set $U^*$ of [D. Schaller, M. Geiß, M. Hellmuth and
P. F. Stadler, *Heuristic algorithms for best match graph editing*
(§5, Eq. (2))][schaller2021heuristic], which is defined there for a digraph with vertex set $V$. -/
noncomputable def forcedEdits {α : Type*} [Fintype α] [DecidableEq α] {S : Type*}
    (G : Digraph α) (σ : α → S) (V : Finset α) : Finset (α × α) := by
  classical
  exact (V ×ˢ V).filter fun p => ∀ H, IsHierarchy V H → p ∈ treeEditSet G σ V H

-- Unfolds membership in `forcedEdits`.
@[simp] theorem mem_forcedEdits {α : Type*} [Fintype α] [DecidableEq α] {S : Type*}
    {G : Digraph α} {σ : α → S} {V : Finset α} {p : α × α} :
    p ∈ forcedEdits G σ V ↔
      p.1 ∈ V ∧ p.2 ∈ V ∧ ∀ H, IsHierarchy V H → p ∈ treeEditSet G σ V H := by
  rw [forcedEdits]
  simp [and_assoc]

/-- **Runs of top-down best match graph editing.** Let $\alpha$ be a finite set, $\sigma$ a
colouring of $\alpha$, and $A$ a rule saying which partitions of a set $W \subseteq \alpha$ may be
chosen when the current digraph on $\alpha$ is $G$. A run on $W$ from $G$ ending with $G'$, $H$ and
$M$ means that the following recursive procedure, started on the vertex set $W$ with the digraph
$G$, can end with the digraph $G'$, having built the tree with cluster set $H$, where $M$ is the
multiset of the edit sets of its steps.

1. On a single vertex $x$ it stops: $G' = G$, $H = \{\{x\}\}$ and $M$ is empty.
2. Otherwise it chooses a partition $\mathscr V$ of $W$ into at least two blocks that $A$ allows
   for $G$ and $W$, and toggles in $G$ the pairs of the unsatisfiable relations
   $U = U(G, \mathscr V)$ on the vertex set $W$, which gives $G_1 = G \mathbin{\triangle} U$. It
   then runs on each block $B$ from $G_1$, ending with $G_B$, $H_B$ and $M_B$. The final digraph
   $G'$ has, between two vertices of a common block $B$, the arcs of $G_B$, and elsewhere the arcs
   of $G_1$; $H$ consists of $W$ and the members of all $H_B$; and $M$ consists of $U$ and the
   members of all $M_B$.

There is no run on the empty vertex set.

Source: introduced here, for Algorithm 2 of [D. Schaller, M. Geiß, M. Hellmuth and P. F. Stadler,
*Heuristic algorithms for best match graph editing* (§5)][schaller2021heuristic], which takes a
properly coloured digraph as input, edits a single digraph in place while recursing into the
blocks one after another, and leaves the choice of each partition open. -/
inductive TopDownRun {α : Type*} [Fintype α] [DecidableEq α] {S : Type*} (σ : α → S)
    (A : Digraph α → (W : Finset α) → Finpartition W → Prop) :
    Finset α → Digraph α → Digraph α → Finset (Finset α) → Multiset (Finset (α × α)) → Prop
  /-- On a single vertex the procedure stops, with no edit. -/
  | leaf (x : α) (G : Digraph α) : TopDownRun σ A {x} G G {{x}} 0
  /-- A step chooses an allowed partition into at least two blocks, toggles its unsatisfiable
  relations and recurses into the blocks from the edited digraph. -/
  | split (W : Finset α) (G : Digraph α) (P : Finpartition W) (hP : 1 < P.parts.card)
      (hA : A G W P) (out : Finset α → Digraph α) (H : Finset α → Finset (Finset α))
      (M : Finset α → Multiset (Finset (α × α)))
      (hrun : ∀ B ∈ P.parts, TopDownRun σ A B
        (G ∆ ⟨fun x y => (x, y) ∈ unsatisfiableRelations G σ W P.parts⟩) (out B) (H B) (M B)) :
      TopDownRun σ A W G
        ⟨fun x y => (∃ B ∈ P.parts, x ∈ B ∧ y ∈ B ∧ (out B).Adj x y) ∨
          ((∀ B ∈ P.parts, x ∈ B → y ∉ B) ∧
            (G ∆ ⟨fun x y => (x, y) ∈ unsatisfiableRelations G σ W P.parts⟩).Adj x y)⟩
        (insert W (P.parts.biUnion H))
        (unsatisfiableRelations G σ W P.parts ::ₘ ∑ B ∈ P.parts, M B)

/-- **Choice rules for consistent top-down editing.** Let $G$ be a digraph on a finite set
$\alpha$, $\sigma$ a colouring of $\alpha$, $W \subseteq \alpha$ a set of vertices and $\mathscr V$
a partition of $W$, with UR-costs taken on the vertex set $W$. The choice of $\mathscr V$ follows
the rules when (1) the UR-cost of $\mathscr V$ is at most that of every partition of $W$ into at
least two blocks, or (2) the Aho graph on $W$ of the informative triples of $G$ has at least two
connected components, the family $\mathscr V_{\mathrm{Aho}}$ of the vertex sets of these
components has UR-cost $0$, and $\mathscr V = \mathscr V_{\mathrm{Aho}}$. An informative triple
$xy|z$ consists of three distinct vertices with $\sigma(x) \neq \sigma(y) = \sigma(z)$ such that
$(x, y)$ is an arc of $G$ and $(x, z)$ is not, and the Aho graph on $W$ joins $x$ and $y$ when
some informative triple $xy|z$ has $x$, $y$ and $z$ in $W$.

Source: introduced here, for the rules of [D. Schaller, M. Geiß, M. Hellmuth and P. F. Stadler,
*Heuristic algorithms for best match graph editing*
(§5, Theorem 3, rules 1 and 2)][schaller2021heuristic], whose rule 2 is stated as an implication:
when the Aho graph is disconnected and the partition into its connected components has UR-cost
$0$, that partition is chosen. -/
def ConsistentChoice {α : Type*} [Fintype α] [DecidableEq α] {S : Type*} (σ : α → S)
    (G : Digraph α) (W : Finset α) (P : Finpartition W) : Prop :=
  (∀ Q : Finpartition W, 1 < Q.parts.card → urCost G σ W P.parts ≤ urCost G σ W Q.parts) ∨
    (1 < (ahoComponents (informativeTriples G σ) W).card ∧
      urCost G σ W (ahoComponents (informativeTriples G σ) W) = 0 ∧
      P.parts = ahoComponents (informativeTriples G σ) W)

-- Unfolds `ConsistentChoice`.
theorem consistentChoice_iff {α : Type*} [Fintype α] [DecidableEq α] {S : Type*} {σ : α → S}
    {G : Digraph α} {W : Finset α} {P : Finpartition W} :
    ConsistentChoice σ G W P ↔
      (∀ Q : Finpartition W, 1 < Q.parts.card → urCost G σ W P.parts ≤ urCost G σ W Q.parts) ∨
        (1 < (ahoComponents (informativeTriples G σ) W).card ∧
          urCost G σ W (ahoComponents (informativeTriples G σ) W) = 0 ∧
          P.parts = ahoComponents (informativeTriples G σ) W) :=
  Iff.rfl

end Domains.Biology.Phylogenetics.BestMatchGraphEditing
