# Time variation of a moving-ball union

Let $m\ge 2$ and $N\ge 1$. Let $c(t)$ be a smooth (infinitely differentiable) motion of $N$ centers in $\mathbb R^m$ for $0\le t\le 1$, with fixed positive radii $r_i$. At an interior time $0<t<1$ when the centers are pairwise distinct, the union volume is differentiable in $t$. Write $V(t)$ for the $m$-dimensional volume of the union of the closed balls with centers $c_i(t)$ and radii $r_i$, and $d_{ij}(t)=\|c_i(t)-c_j(t)\|$. With the Dirichlet–Voronoi walls $\widetilde W_{ij}$ of Csikós evaluated at time $t$,

$$
V'(t)=\sum_{1\le i<j\le N} d_{ij}'(t)\,\operatorname{Vol}_{m-1}(\widetilde W_{ij}),
$$

where the wall measure is Euclidean volume in the equal-power hyperplane.

## Depends on

- [Euclidean volume](../../../../convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md), in the ambient space and in the wall hyperplanes.
- [Csikós’s Dirichlet–Voronoi walls](csikos-dirichlet-voronoi-walls.md).

## Proof depends on

- [Spherical boundary flux of a moving-ball union](spherical-boundary-flux-of-a-moving-ball-union.md), for differentiability and equation (1). Distinct centers imply distinct balls of positive radius.
- [Wall balance for a truncated Dirichlet–Voronoi cell](wall-balance-for-a-truncated-dirichlet-voronoi-cell.md), for the signed replacement of each spherical flux by its incident wall fluxes.
- Differentiation of the Euclidean norm at a nonzero vector. The two ordered contributions of each wall combine into the derivative of the distance between its two centers.

## Expansion

Separate the remaining analytic prerequisites of the spherical-flux formula from the facet and normal prerequisites of the wall balance. In the final sum each symmetric wall is counted once, with the positive union sign.

## Related results

- The companion [intersection formula](time-variation-of-moving-ball-intersection.md) uses farthest-point walls and an opposite sign.

## Sources

- B. Csikós, [*On the Volume of the Union of Balls*](https://link.springer.com/content/pdf/10.1007/PL00009395.pdf), *Discrete Comput. Geom.* 20 (1998), 449–461, journal PDF: §1, p. 449 (positive radii); §2, pp. 451–452, Theorem 2.3 and equation (1); §3, p. 453 (strict-region closures and their truncated walls); §4, pp. 453–454, Theorem 4.1 and equation (3) for the displayed union formula.
- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §3, p. 226, property (iv) for the outward-normal signs; §5, pp. 227–228, Theorem 2 and its proof for the sign in the companion intersection formula.
