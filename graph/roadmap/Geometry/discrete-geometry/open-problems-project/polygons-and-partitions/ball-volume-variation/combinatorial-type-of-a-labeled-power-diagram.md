# Combinatorial type of a labeled power diagram

Let $N\ge 1$ and take pairwise distinct centers $c=(c_1,\ldots,c_N)$ in $\mathbb R^m$ with positive radii $r_1,\ldots,r_N$ as the power weights. The nearest-point and farthest-point power cells $C_i^-(c)$ and $C_i^+(c)$ carry their [faces](faces-of-a-power-cell.md), each cut out by a set of labels.

**Definition.** The **combinatorial type** of the labeled power diagram of $c$ is the family of maps

$$
S\longmapsto\dim\Bigl(C_i^{\pm}(c)\cap\bigcap_{j\in S}H_{ij}(c)\Bigr)\in\{-\infty,0,1,\ldots,m\},
$$

one for each sign $\pm$ and each site $i$, taken over all subsets $S\subseteq\{1,\ldots,N\}\setminus\{i\}$, with $\dim\emptyset=-\infty$. Two configurations have the **same combinatorial type** when these maps agree for both signs, every site and every subset: the same sets of labels cut out faces, and the faces they cut out have the same dimensions.

The type is a property of the labeled diagram, not of the diagram as a set: the labels are part of the data, so two configurations of the same type have their cells matched site by site and face by face.

## Depends on

- [Faces of a power cell](faces-of-a-power-cell.md).
- [Nearest-point power cells](../../../../../ComputerScience/computational-geometry/voronoi-diagrams/power-diagram.md).
- [Farthest-point power cell](farthest-point-power-cell.md).

## Informally uses

- [Face lattice of a polytope](../../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/face-lattice.md), whose isomorphism class is the combinatorial type of a polytope; the type here records the dimensions of the faces cut out by each set of labels, a labeled form of that notion for the cells.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §6, p. 229: "Those values of $t$, where the combinatorial type of $C_i$ and $C^i$ changes depends on a polynomial condition on the vertices of the Voronoi regions."; the source uses the term without defining it, and this page fixes the reading as the dimensions of the faces each set of labels cuts out.
- K. Fukuda, [*Lecture Notes on Oriented Matroids and Geometric Computation*](https://www.cs.mcgill.ca/~fukuda/download/paper/eth_omgc040616.pdf), ETH Zurich lecture (Fukuda 2000), version of 16 June 2004, §0.3, p. 0–3: "Let $P$ be a polytope in $\mathbb R^d$. The set of all faces of $P$, denoted by $\mathcal F(P)$, ordered by set inclusion is called the face lattice of the polytope." and "A large part of convex polytope theory has been devoted to study the set $\mathcal F(P)$.", the notion of combinatorial structure that the reading follows for faces of the cells.
