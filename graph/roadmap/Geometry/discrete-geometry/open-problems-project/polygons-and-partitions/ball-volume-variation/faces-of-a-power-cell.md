# Faces of a power cell

Let $N\ge 1$ and take pairwise distinct centers $c_1,\ldots,c_N$ in $\mathbb R^m$ with positive radii $r_1,\ldots,r_N$, used as the power weights $r_i^2$. Write $C_i^-$ for the closed nearest-point power cell and $C_i^+$ for the closed farthest-point power cell of the site $i$. Each is an intersection of closed half-spaces, one for every other site $j$, bounded by the hyperplane $H_{ij}$ of equal power for the sites $i$ and $j$, so each is a closed convex polyhedron $\{x:Ax\le b\}$ with one inequality for each $j\ne i$.

**Definition.** A **face** of $C_i^{\pm}$ is a nonempty set of the form

$$
C_i^{\pm}\cap\bigcap_{j\in S}H_{ij},\qquad S\subseteq\{1,\ldots,N\}\setminus\{i\},
$$

obtained by turning the inequalities of the labels in $S$ into equations; the empty set $S$ gives the cell itself. The dimension of a face is the dimension of its affine hull. A **facet** is a face of dimension $\dim C_i^{\pm}-1$, so that a facet of a lower-dimensional cell is one dimension below the cell, and the faces of smaller dimension are the lower-dimensional faces: edges, vertices and everything between. A truncated wall $W_{ij}^{\pm}$ of this folder may have any dimension, so it need not be a facet.

These are the faces of the polyhedron in the usual sense: the nonempty faces of a polyhedron $\{x:Ax\le b\}$ are exactly the nonempty sets obtained from the system by setting some of the inequalities to equations, and there are finitely many.

That the faces depend only on the centers and the differences of the weights (squared radii), not on the weights themselves, is the second claim of [Regularity under common squared-radius variation](regularity-under-squared-radius-variation.md).

## Depends on

- [Nearest-point power cells](../../../../../ComputerScience/computational-geometry/voronoi-diagrams/power-diagram.md), including the equal-power hyperplane.
- [Farthest-point power cell](farthest-point-power-cell.md).

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §3, p. 225, the cells, and §6, p. 229, which speaks of the faces of the cells without defining them; this page fixes the reading as the faces of the polyhedron in the sense below.
- K. Fukuda, [*Lecture Notes on Oriented Matroids and Geometric Computation*](https://www.cs.mcgill.ca/~fukuda/download/paper/eth_omgc040616.pdf), ETH Zurich lecture (Fukuda 2000), version of 16 June 2004, §0.1, pp. 0–1 to 0–2, Theorem 0.1: faces are obtained by turning defining inequalities into equalities. This gives finiteness. See also §0.3, pp. 0–3 to 0–4, for face structure and the codimension-one convention for facets, stated there for polytopes and used here with the same definition for the polyhedra that are the cells.
