# A finite group acting on a tree fixes a vertex or an edge

Let a finite group $G$ act by graph automorphisms on a non-empty tree $T$, a connected undirected simple graph without cycles. Inversions, elements exchanging the two endpoints of an edge, are allowed. Then some vertex of $T$ is fixed by every element of $G$, or some edge $\{v,v'\}$ of $T$ is mapped to itself by every element of $G$ (possibly with its endpoints exchanged).

## Depends on

- [Action of a monoid or a group on a set](../../permutation-groups/group-actions/group-action.md)
- [Orbit of a point under a group action](../../permutation-groups/group-actions/orbit.md)

## Proof depends on

The prerequisites to separate are described under Expansion.

## Expansion

Separate the finiteness of the subtree spanned by one vertex orbit, the existence of a centre (a vertex or an edge) of a finite tree that every automorphism preserves, and the invariance of the spanned subtree under $G$.

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Proposition 3.1.16 (proof left as an exercise via a minimal orbit and paths between its vertices).
- Trees as in Mathlib's [`SimpleGraph.IsTree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Acyclic.lean#L56 "SimpleGraph.IsTree"): a simple graph that is connected, which includes being non-empty, and has no cycles; this matches Löh, Definitions 2.1.1, 2.1.6 and 2.1.8.
