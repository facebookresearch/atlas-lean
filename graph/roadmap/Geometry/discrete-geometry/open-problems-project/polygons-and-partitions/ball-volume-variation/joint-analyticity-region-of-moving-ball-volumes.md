# The region of joint analyticity of moving-ball volumes

Let $m\ge 2$ and $N\ge 1$. Let $c(t)$ be a real-analytic motion of $N$ centers in $\mathbb R^m$ on $[0,1]$, pairwise distinct at every time, with fixed positive base radii $r_i$, and let $U_m(t;s)$ and $I_m(t;s)$ be the union and common-intersection volumes of the balls of radii $r_i(s)=\sqrt{r_i^2+s}$.

**Definition.** Let $\mathcal U$ be the set of pairs $(t,s)\in[0,1]\times(0,\infty)$ such that

1. the [combinatorial type](combinatorial-type-of-a-labeled-power-diagram.md) of the labeled power diagram of $c$ is constant on a relatively open subinterval of $[0,1]$ containing $t$, and
2. for every site $i$ and both signs, the sphere $S\bigl(c_i(t),r_i(s)\bigr)$ is [tangent](sphere-tangent-to-a-cell-face.md) to no face of $C_i^{\pm}(c(t))$, of any dimension.

**Theorem.** The set $\mathcal U$ is open and dense in $[0,1]\times(0,\infty)$, and both $U_m$ and $I_m$ are real-analytic in $t$ and $s$ jointly on $\mathcal U$.

## Depends on

- [Ball volumes with a common squared-radius increment](ball-volumes-with-common-squared-radius-increment.md).
- [Combinatorial type of a labeled power diagram](combinatorial-type-of-a-labeled-power-diagram.md).
- [A sphere tangent to a face of a power cell](sphere-tangent-to-a-cell-face.md).
- [Faces of a power cell](faces-of-a-power-cell.md).

## Proof depends on

- [Finitely many combinatorial changes along an analytic motion](finitely-many-combinatorial-changes.md), for the density of the first condition.
- [Coning a truncated power cell from its center](coning-a-truncated-power-cell.md), for the volumes in terms of the truncated walls.
- [Truncated walls of power cells](truncated-walls-of-power-cells.md).
- [Regularity under common squared-radius variation](regularity-under-squared-radius-variation.md), for the independence of the untruncated cells from $s$.
- The tiling of the union and of the common intersection by the truncated cells, property (i) of §3, p. 226 of the source: the truncated nearest-point cells cover the union of the balls with disjoint interiors, and the truncated farthest-point cells cover their common intersection.

## Proof sketch

The union and the intersection decompose over the sites: the union of the balls is covered by the truncated nearest-point cells $C_i^-\cap B(c_i(t),r_i(s))$ with disjoint interiors, and the common intersection by the truncated farthest-point cells, so $U_m$ and $I_m$ are the sums over $i$ of their volumes. Coning each truncated cell from its center writes that volume through the areas of the truncated walls and of the spherical piece.

Fix $(t,s)$ satisfying the two conditions. The faces of the cells depend on $t$ alone, analytically, since the radii enter the cells only through the differences of their squares, which the common increment leaves fixed. Because no sphere is tangent to a face, each truncated wall is cut out of its face by a sphere meeting it transversally, so by induction on the dimension — the case $m=1$ being a point moving analytically — its area is an analytic function of $t$ and $s$ near $(t,s)$, and so is the area of the spherical piece. Hence both volumes are jointly analytic near $(t,s)$.

The set is open because both conditions are open, and dense because the first fails at finitely many times and, at each fixed $t$, the second fails at finitely many values of $s$: tangency of $S(c_i(t),r_i(s))$ to a face asks $r_i^2+s$ to equal the squared distance from $c_i(t)$ to the affine hull of that face, one value of $s$ for each of the finitely many faces.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §6, p. 229, the paragraph beginning "Given that the configuration $p(t)$ is an analytic function of $t$, we wish to define an open, dense region $U$ in the set $[0,1]\times(0,\infty)$, where the volume functions $V_n(t,s)$ and $\bar V_n(t,s)$ are analytic in $s$ and $t$ simultaneously", through "Then the set $U$ is open and dense in $[0,1]\times(0,\infty)$ and $V_n(t,s)$ and $\bar V_n(t,s)$ are analytic in $s$ and $t$ simultaneously."; the phrase "the faces of $C_i$ or $\bar C_i$" is read here as the faces of the untruncated cells, which is the sensible reading, though the next sentence of the source writes the truncated ones.
