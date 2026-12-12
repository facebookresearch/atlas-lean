# A group is free if and only if it acts freely on a tree

A group $G$ is free if and only if it admits a free action by graph automorphisms on a non-empty tree, that is, a connected undirected simple graph without cycles. A free action has no inversions: no element maps an edge to itself with its endpoints exchanged.

Proof sketch: a free group acts freely on its Cayley graph with respect to a free basis, which is a tree. Conversely, a free action on a tree has a spanning tree, a subtree meeting every vertex orbit exactly once; contracting its translates produces a Cayley tree of $G$ for a generating set to which the Cayley-tree criterion applies.

## Depends on

- [Free action of a group on a graph](free-action-on-a-graph.md)
- [Free group](../free-group.md)

## Proof depends on

- [The Cayley graph of a free group with respect to a free basis is a tree](cayley-graph-of-a-free-group-is-a-tree.md)
- [A generating set whose Cayley graph is a tree is a free basis](cayley-tree-criterion-for-free-generation.md)

Further prerequisites to separate are described under Expansion.

## Expansion

Separate the definition of a spanning tree of an action (Löh, Definition 3.2.2), its existence by Zorn's lemma for every action on a connected graph (Löh, Theorem 3.2.4), and the reconstruction of a Cayley tree from the essential edges leaving a spanning tree (Löh, Section 3.2.2), including the check that the resulting generating set satisfies $st\ne e$.

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Theorem 3.2.1, Definition 3.2.2 and Theorem 3.2.4.
- Trees as in Mathlib's [`SimpleGraph.IsTree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Acyclic.lean#L56 "SimpleGraph.IsTree"): a simple graph that is connected, which includes being non-empty, and has no cycles; this matches Löh, Definitions 2.1.1, 2.1.6 and 2.1.8.
