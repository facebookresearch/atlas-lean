# Characterization of finitely generated virtually free groups via tree actions

A finitely generated group is virtually free if and only if it is the fundamental group of a finite graph of finite groups, and if and only if it acts properly and cocompactly by graph automorphisms on a locally finite tree.

**Theorem (Karrass–Pietrowski–Solitar; Dunwoody; Serre).** For a finitely generated group $G$, the following three conditions are equivalent:

1. $G$ is **virtually free** (contains a free subgroup of finite index);
2. $G$ is isomorphic to the fundamental group of a finite graph of finite groups;
3. $G$ acts properly discontinuously (with finite vertex stabilizers) and cocompactly by graph automorphisms on a locally finite tree $T$.

## Expansion

Decompose the equivalence into modular prerequisites:

1. **$(2) \Leftrightarrow (3)$ via Bass–Serre theory**: a finite graph of finite groups acts properly and cocompactly on its locally finite Bass–Serre tree, and conversely an action on a locally finite tree (after barycentric subdivision) produces a finite quotient graph of finite vertex groups.
2. **$(2) \Rightarrow (1)$ via finite quotients (Serre, *Trees*, Ch. II, §2.6, Proposition 11)**: every fundamental group $G$ of a finite graph of finite groups admits a homomorphism onto a finite group $Q$ that is injective on every vertex group $G_v$; its finite-index kernel acts freely on the Bass–Serre tree and is therefore free.
3. **$(1) \Rightarrow (2)$ via Stallings' theorem and Dunwoody accessibility**: a finitely generated virtually free group is finitely presented, so iterating Stallings splittings over finite subgroups terminates after finitely many steps (Dunwoody 1985) at one-ended or finite vertex groups; since a virtually free group has no one-ended subgroups, all terminal vertex groups are finite.

## Depends on

- [Stallings' theorem on ends of groups](stallings-ends-theorem.md)
- [Free group](../../../../GroupTheory/free-groups/free-group.md)
- [Index of a subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)

## Proof depends on

- [Stallings' theorem on ends of groups](stallings-ends-theorem.md)
- [A group is free if and only if it acts freely on a tree](../../../../GroupTheory/free-groups/free-groups-and-actions-on-trees/free-groups-are-the-groups-acting-freely-on-trees.md)
- [A finite group acting on a tree fixes a vertex or an edge](../../../../GroupTheory/free-groups/free-groups-and-actions-on-trees/finite-group-actions-on-trees-have-a-fixed-point.md)

## Sources

- A. Karrass, A. Pietrowski, and D. Solitar, *Finite and infinite cyclic extensions of free groups*, Journal of the Australian Mathematical Society 16 (1973), 458–466, [DOI 10.1017/S1446788700015445](https://doi.org/10.1017/S1446788700015445).
- M. J. Dunwoody, *The accessibility of finitely presented groups*, Inventiones Mathematicae 81 (1985), 449–457, [DOI 10.1007/BF01388581](https://doi.org/10.1007/BF01388581).
- Jean-Pierre Serre, *Trees*, Springer Monographs in Mathematics, Springer, 2003, [DOI 10.1007/978-3-642-61856-7](https://doi.org/10.1007/978-3-642-61856-7), Chapter II, Section 2.6, Proposition 11.
