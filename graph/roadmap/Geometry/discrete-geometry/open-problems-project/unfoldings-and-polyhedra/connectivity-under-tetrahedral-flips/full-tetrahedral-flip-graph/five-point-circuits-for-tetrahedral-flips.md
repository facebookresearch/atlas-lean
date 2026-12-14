# Five-point circuits and fixed-vertex tetrahedral flips

Let $A\subset\mathbb R^3$ be a finite point set with three-dimensional convex hull and no four points coplanar. Let $T$ be a [tetrahedralization of $A$ using every point](../../tetrahedralizations-using-every-point.md), a set of four-element subsets of $A$, its cells. For a circuit $C\subseteq A$ of five points, take its Radon partition $C=C_+\sqcup C_-$. The vertex sets of the tetrahedra of its two local triangulations are

$$
\mathcal T_\pm(C)=\{C\setminus\{p\}:p\in C_\pm\}.
$$

When the sides of the partition have sizes $2$ and $3$, and all the cells of $\mathcal T_\epsilon(C)$ belong to $T$ for a sign $\epsilon\in\{+,-\}$, then $\bigl(T\setminus\mathcal T_\epsilon(C)\bigr)\cup\mathcal T_{-\epsilon}(C)$ is again a tetrahedralization of $A$ using every point. This is a geometric 2-to-3 or 3-to-2 flip that retains every site of $A$. A partition of sizes $1$ and $4$ instead gives a vertex insertion or deletion and does not give a fixed-vertex move.

## Expansion

Statement prerequisites:

- [General position of affine points](../../../../part-01/convex-and-general-position-of-point-sets/is-general-position.md), for the no-four-coplanar hypothesis.
- [Tetrahedralizations of a point set using every point](../../tetrahedralizations-using-every-point.md), for $T$ and its cells.

Proof prerequisites:

- The signed affine dependence of a circuit is unique up to a nonzero scale and has no zero coefficient. Its positive and negative supports give the Radon partition, unordered if the sign is not fixed. The convex hulls of the two supports intersect in their relative interiors.
- The two circuit triangulations and the common-link rule for a geometric bistellar flip: Pournin and Liebling, §2, Theorem 3 and Definition 4; Santos, §1.2, Lemma 1.13 and Definition 1.14.

## Sources

- L. Pournin and T. M. Liebling, [*Constrained paths in the flip-graph of regular triangulations*](https://doi.org/10.1016/j.comgeo.2006.07.001), *Computational Geometry* 37(2) (2007), 134–140, §2, Figure 1(d), Theorem 3 and Definition 4.
- F. Santos, “Geometric bistellar flips: the setting, the context and a construction”, *Proceedings of the International Congress of Mathematicians, Madrid 2006*, Vol. III, European Mathematical Society (2007), 931–962, doi:[10.4171/022-3/46](https://doi.org/10.4171/022-3/46); [author version](https://arxiv.org/abs/math/0601746v1), §1.2, signed circuits and the local replacement rule.
