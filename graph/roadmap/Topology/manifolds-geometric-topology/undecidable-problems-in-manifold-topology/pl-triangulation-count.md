# Cumulative triangulation count of a compact PL 4-manifold

Fix a compact piecewise linear (PL) $4$-manifold $M_0$ represented by a finite triangulation $T_0$. In the combinatorial description, $T_0$ is a $4$-dimensional complex in which each vertex link is PL homeomorphic to a $3$-simplex or to the boundary of a $4$-simplex. The PL homeomorphism class, not the particular choice of $T_0$, specifies $M_0$.

A **triangulation** of $M_0$ is a finite abstract simplicial complex $K$ whose polyhedron $|K|$ is PL homeomorphic to $M_0$. Count two such triangulations as one precisely when they are simplicially isomorphic. Write $[K]_{\mathrm{simp}}$ for the resulting class and $c(K)$ for the number of nonempty faces of $K$, including vertices and counting all dimensions.

For each integer $N\ge 1$, the **cumulative triangulation count** is

$$
s_{M_0}(N)=\#\{[K]_{\mathrm{simp}}:K\text{ triangulates }M_0,\ c(K)\le N\}.
$$

The count is zero if there are no such triangulations.

## Depends on

- [Compact space](../../topological-spaces/compact-space.md)
- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Largest face size](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/top-card.md), for the dimension
- [Link](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/link.md)
- [Simplicial isomorphism of finite complexes](simplicial-isomorphism.md)
- [PL homeomorphism of finite simplicial complexes](pl-homeomorphism-of-complexes.md)

## Proof depends on

None.

## Sources

- A. Nabutovsky and R. Ben-Av, [*Noncomputability arising in dynamical triangulation model of four-dimensional quantum gravity*](https://arxiv.org/pdf/hep-lat/9208014v1), Communications in Mathematical Physics 157 (1993), 93–98, p. 2 of the linked version for the convention on triangulations, and p. 4 immediately before Equation (1) for the count.
- W. B. R. Lickorish, [*Simplicial moves on complexes and manifolds*](https://arxiv.org/pdf/math/9911256v1), Geometry & Topology Monographs 2 (1999), 299–320, §2, Definition 2.2 and the following paragraph, p. 302, for the combinatorial description of a PL manifold.
