# A group is free if and only if it acts freely on a tree

A group $G$ is free if and only if it admits a free action by graph automorphisms on a non-empty tree, that is, a connected undirected simple graph without cycles. A free action has no inversions: no element maps an edge to itself with its endpoints exchanged.

Proof sketch: a free group acts freely on its Cayley graph with respect to a free basis, which is a tree. Conversely, a free action on a tree has a spanning tree, a subtree meeting every vertex orbit exactly once; contracting its translates produces a Cayley tree of $G$ for a generating set to which the Cayley-tree criterion applies.

## Depends on

- [Tree (undirected simple graph)](../../../GraphTheory/paths-cycles-connectivity/trees/tree.md)
- [Group action by graph automorphisms](../../../GraphTheory/algebraic-graph-theory/cayley-graphs-and-graph-symmetry/schottky-groups-acting-on-trees/graph-action.md)
- [Free action of a group on a graph](free-action-on-a-graph.md)
- [Free group](../free-group.md)

## Proof depends on

- [Indexed free basis of a group](../indexed-free-bases-of-groups/basis-data.md)
- [Uniqueness of roots in a free group](unique-roots-in-a-free-group.md)
- [Freeness on vertices and absence of inversions](is-free-graph-action-iff.md)
- [Orbit of a vertex under a group action](../../permutation-groups/group-actions/orbit.md)
- [Zorn's lemma](../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md)
- [The Cayley graph of a free group with respect to a free basis is a tree](cayley-graph-of-a-free-group-is-a-tree.md)
- [A generating set whose Cayley graph is a tree is a free basis](cayley-tree-criterion-for-free-generation.md)

Further prerequisites to separate are described under Expansion.

## Expansion

- Define a *spanning tree of an action* of $G$ on a connected simple graph $X$ as a subgraph $T' \subseteq X$ that is a tree and contains exactly one vertex from each $G$-orbit of vertices of $X$ (Löh, 2022, Section 3.2.1, Definition 3.2.2, p. 65).
- Prove that the union of any nonempty chain of subtrees of a connected graph $X$ each meeting every $G$-orbit in at most one vertex is a subtree of $X$ meeting every $G$-orbit in at most one vertex (stated without proof in Löh, 2022, Section 3.2.1, Theorem 3.2.4, p. 66).
- Prove that if every chain in a family $\mathcal{S}$ of subsets has an upper bound in $\mathcal{S}$, then $\mathcal{S}$ contains a maximal element (Mathlib, `zorn_subset`).
- Prove that a maximal subtree $T'$ of a connected graph $X$ meeting every $G$-orbit in at most one vertex meets every $G$-orbit in exactly one vertex (Löh, 2022, Section 3.2.1, Theorem 3.2.4, p. 66).
- Prove that for a free action of $G$ on a tree $T$ with spanning tree $T'$, the set $\widetilde{S} = \{g_e \in G \mid e \text{ is an essential edge joining } T' \text{ to } g_e \cdot T'\}$ contains neither the identity nor any element of order $2$ (Löh, 2022, Section 3.2.2, p. 68).
- Prove that $\widetilde{S}$ is closed under inversion and that distinct essential edges yield distinct elements $g_e \in \widetilde{S}$ (Löh, 2022, Section 3.2.2, p. 68).
- Prove that every subset $S \subseteq \widetilde{S}$ satisfying $S \cap S^{-1} = \emptyset$ and $S \cup S^{-1} = \widetilde{S}$ generates $G$ (Löh, 2022, Section 3.2.2, pp. 68–69).
- Prove that every cycle in $\operatorname{Cay}(G, S)$ lifts through translates $g_j \cdot T'$ to a cycle in $T$ (Löh, 2022, Section 3.2.2, p. 69).
- Prove that no element of a free generating set $S$ of a free group $F$ has order $2$ (Löh, 2022, Section 3.2, Theorem 3.2.1, part I, p. 65).

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Theorem 3.2.1, Definition 3.2.2 and Theorem 3.2.4.
- Trees as in Mathlib's [`SimpleGraph.IsTree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Acyclic.lean#L56 "SimpleGraph.IsTree"): a simple graph that is connected, which includes being non-empty, and has no cycles; this matches Löh, Definitions 2.1.1, 2.1.6 and 2.1.8.
- Mathlib (`fc4f59e5`), [`zorn_subset`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Zorn.lean#L148 "zorn_subset").
