# The fixed-vertex flip graph of a point set in space

The fixed-vertex flip graph of a point set in general position in space has the tetrahedralizations that use every point as its nodes, and joins two of them when a 2-to-3 or 3-to-2 flip on five of the points turns one into the other.

**Definition.** Let $A\subset\mathbb R^3$ be a finite set in [general position](../../../../part-01/convex-and-general-position-of-point-sets/is-general-position.md), no four of its points coplanar, whose convex hull is three-dimensional. For a [circuit](five-point-circuits-for-tetrahedral-flips.md) $C\subseteq A$ of five points, a minimal affinely dependent subset, let $C=C_+\sqcup C_-$ be its Radon partition, the only partition of $C$ into two parts whose convex hulls intersect, and let

$$
\mathcal T_\pm(C)=\{C\setminus\{p\}:p\in C_\pm\}
$$

be the sets of vertex sets of the tetrahedra of its two triangulations. The *fixed-vertex flip graph* $G(A)$ is the simple graph whose nodes are the [tetrahedralizations of $A$ using every point](tetrahedralizations-using-every-point.md). Two nodes $T\neq T'$ are adjacent exactly when there are a circuit $C\subseteq A$ of five points whose Radon partition has parts of sizes $2$ and $3$, and a sign $\epsilon\in\{+,-\}$, such that

$$
\mathcal T_\epsilon(C)\subseteq T\qquad\text{and}\qquad T'=\bigl(T\setminus\mathcal T_\epsilon(C)\bigr)\cup\mathcal T_{-\epsilon}(C).
$$

The move from $T$ to $T'$ is a 2-to-3 flip when $|C_\epsilon|=2$ and a 3-to-2 flip when $|C_\epsilon|=3$, and the reverse move from $T'$ to $T$ uses the sign $-\epsilon$. A circuit whose partition has a part with one point gives a flip that inserts or deletes that point, so it joins no two nodes of $G(A)$.

This is Santos's graph of flips (Definition 1.14), restricted to triangulations that use every point of $A$ and to flips of types $(2,3)$ and $(3,2)$. For five points spanning space, each cell of $\mathcal T_\epsilon(C)$ is a tetrahedron whose link in $T$ is $\{\varnothing\}$, so Santos's condition that these cells have a common link reduces to $\mathcal T_\epsilon(C)\subseteq T$.

## Depends on

- [General position of affine points](../../../../part-01/convex-and-general-position-of-point-sets/is-general-position.md), for the no-four-coplanar hypothesis.
- [Tetrahedralizations of a point set using every point](tetrahedralizations-using-every-point.md), for the nodes.
- [Five-point circuits and fixed-vertex tetrahedral flips](five-point-circuits-for-tetrahedral-flips.md), for the Radon partition and the triangulations $\mathcal T_\pm(C)$.

## Proof depends on

None.

## Sources

- F. Santos, “Geometric bistellar flips: the setting, the context and a construction”, *Proceedings of the International Congress of Mathematicians, Madrid 2006*, European Mathematical Society (2007), 931–962, doi:[10.4171/022-3/46](https://doi.org/10.4171/022-3/46); [author version](https://arxiv.org/abs/math/0601746v1), §1.2: circuits as minimal affinely dependent sets and their Radon partitions, Lemma 1.13, Definition 1.14 with the graph of flips, and the remark that an $(i,j)$ flip can be reversed by a $(j,i)$ flip.
- [The Open Problems Project, problem 28](https://topp.openproblem.net/p28), Statement: the flip graph with 2-to-3 and 3-to-2 bistellar flips.
