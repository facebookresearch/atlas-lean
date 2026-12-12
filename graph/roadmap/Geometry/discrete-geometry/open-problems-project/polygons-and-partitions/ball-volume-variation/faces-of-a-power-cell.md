# Faces of a power cell

Let $N\ge 1$ and take pairwise distinct centers $c_1,\ldots,c_N$ in $\mathbb R^m$ with positive radii $r_1,\ldots,r_N$, used as the power weights $r_i^2$. Write $C_i^-$ for the closed nearest-point power cell and $C_i^+$ for the closed farthest-point power cell of the site $i$. Each is an intersection of closed half-spaces, one for every other site $j$, bounded by the hyperplane $H_{ij}$ of equal power for the sites $i$ and $j$, so each is a closed convex polyhedron.

**Definition.** A **face** of $C_i^{\pm}$ is a subset of the form

$$
C_i^{\pm}\cap\bigcap_{j\in S}H_{ij},\qquad S\subseteq\{1,\ldots,N\}\setminus\{i\},
$$

that is nonempty; the empty set $S$ gives the cell itself. A face of dimension $m-1$ is a **facet**, and the faces with $S\neq\emptyset$ of smaller dimension are the lower-dimensional faces: edges, vertices and everything between. A truncated wall $W_{ij}^{\pm}$ of this folder may have any dimension, so it need not be a facet. A cell has finitely many faces, each is itself a closed convex polyhedron, and the faces of a face are faces of the cell.

The faces of a power cell depend on the centers and on the differences $r_i^2-r_j^2$ of the squared weights, not on the weights themselves: the hyperplane $H_{ij}$ is the set where $\|x-c_i\|^2-r_i^2=\|x-c_j\|^2-r_j^2$, and adding a common increment to every squared radius leaves it unchanged.

## Depends on

- [Nearest-point power cells](../../../../../ComputerScience/computational-geometry/voronoi-diagrams/power-diagram.md), including the equal-power hyperplane.
- [Farthest-point power cell](farthest-point-power-cell.md).

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §3, p. 225, the cells and their walls, and §6, p. 229, "Each of the faces of the cells $C_i$ and $\bar C_i$ is a function of $t$ alone, considering each $r_i$ as a constant."
