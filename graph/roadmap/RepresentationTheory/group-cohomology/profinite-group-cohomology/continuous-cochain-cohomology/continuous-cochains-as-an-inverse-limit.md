# Continuous cochains as an inverse limit

Let $G$ be a profinite group and $A$ a [compact](../../../../Topology/topological-spaces/compact-space.md) $G$-module with a presentation $A = \varprojlim_{n \in \mathbb{N}} A_n$ as a countable inverse limit of finite discrete $G$-modules whose transition maps are surjective. Then there is an isomorphism of complexes of [abelian groups](../../../../GroupTheory/group-basics/abelian-group.md) between the [continuous homogeneous cochain](continuous-cohomology.md) complex $C^\bullet_{\mathrm{cts}}(G, A)$ of $A$ and the inverse limit over $n$ of the [cochain complexes](../../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md) $C^\bullet(G, A_n)$ of the $A_n$, induced by the natural maps, in every degree $i \ge 0$.

## Expansion

- Prove that a map $G^{i+1}\to A$ is continuous if and only if each composite $G^{i+1}\to A\to A_n$ is continuous, and that these composites commute with the coboundary maps (stated without proof in Neukirch, Schmidt and Wingberg, 2020, proof of Theorem (2.7.5), p. 142).

## Depends on

- [Compact space](../../../../Topology/topological-spaces/compact-space.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Continuous cohomology](continuous-cohomology.md)
- [Cochain complexes](../../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md)

## Proof depends on

None.

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, Cohomology of Number Fields, 2nd ed., electronic edition, version 2.3 (May 2020), [https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/](https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/): Chapter II, §7, proof of Theorem (2.7.5), pp. 141–142.
- Version read for the located steps: NSW2.3.pdf, electronic edition version 2.3 (May 2020) from the authors' page, 840 pages, SHA-256 abbb7cdefc9ecb3350286c3cba36fe36a90c103257ff8f64173e09a50afdcb91.
