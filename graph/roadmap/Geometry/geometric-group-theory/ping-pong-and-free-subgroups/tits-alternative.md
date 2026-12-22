# Tits alternative

Let $K$ be a field, let $n\ge1$ and let $G$ be a finitely generated subgroup of $\mathrm{GL}(n,K)$. Then either $G$ contains a free subgroup of rank $2$, or $G$ contains a solvable subgroup of finite index. The two alternatives exclude each other.

## Depends on

- [Free group](../../../GroupTheory/free-groups/free-group.md)
- [Solvable group](../../../GroupTheory/soluble-finite-groups/solvable-group.md)
- [Finitely generated group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Index of a subgroup](../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)

## Proof depends on

- [Ping-pong lemma for free groups](ping-pong-lemma-for-free-groups.md)

## Expansion

Separate the mutual exclusivity (a virtually solvable group contains no free subgroup of rank $2$); the recognition of free subgroups by ping-pong; and the eigenvalue analysis (proximal elements, the choice of a suitable local field and representation) that sets up ping-pong, which Löh sketches and refers to Druţu and Kapovich for in full.

- Prove that every subgroup of a group that contains a solvable subgroup of finite index itself contains a solvable subgroup of finite index (not covered in Löh, 2022, Section 3.4.3).
- Prove that a free group of rank at least $2$ contains no solvable subgroup of finite index (stated without proof in Löh, 2022, Section 5.3.1, Example 5.3.4).
- Prove that if a group $G$ acts on a set $X$, $(a_i)_{i\in I}$ are elements of $G$ indexed by a set $I$ with at least two elements, and there are subsets $X_i,Y_i\subseteq X$ with every $X_i$ non-empty, the $X_i$ pairwise disjoint, the $Y_i$ pairwise disjoint, $X_i\cap Y_j=\emptyset$ for all $i,j\in I$, $a_i\cdot(X\setminus Y_i)\subseteq X_i$ and $a_i^{-1}\cdot(X\setminus X_i)\subseteq Y_i$, then the $a_i$ freely generate a free subgroup of $G$ ([Ping-pong lemma for free groups](ping-pong-lemma-for-free-groups.md)).
- Prove that if a finitely generated subgroup $G$ of $\mathrm{GL}(n,\mathbb C)$ contains no solvable subgroup of finite index, then there are a locally compact field $k'$, a finite-dimensional linear representation of $G$ over $k'$ and two elements of $G$ whose actions on the projective space of that representation satisfy, for suitable subsets, the hypotheses of the ping-pong lemma (stated without proof in Löh, 2022, Section 3.4.3).

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Theorem 3.4.8 (with a sketch of the proof and Example 3.4.9).
