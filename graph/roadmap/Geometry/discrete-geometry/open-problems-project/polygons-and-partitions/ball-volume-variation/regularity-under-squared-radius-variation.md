# Regularity under common squared-radius variation

Let $m\ge 2$ and $N\ge 1$. For $0\le t\le 1$, let $c(t)$ be a smooth (infinitely differentiable) motion of $N$ centers in $\mathbb R^m$, pairwise distinct at every time. Fix positive, time-independent base radii $r_i$, and use the common squared-radius increment $s>0$. The union and common-intersection volumes $U_m(t;s)$ and $I_m(t;s)$ are jointly continuously differentiable in $t$ and $s$. At each fixed $t$, both the nearest-point and the farthest-point untruncated power cells are independent of $s$.

## Depends on

- [Ball volumes with a common squared-radius increment](ball-volumes-with-common-squared-radius-increment.md).
- [Nearest-point power cells](../../../../../ComputerScience/computational-geometry/voronoi-diagrams/power-diagram.md).
- [Farthest-point power cell](farthest-point-power-cell.md).

## Proof depends on

- [Power cells do not depend on a common squared-radius increment](power-cells-under-a-common-squared-radius-increment.md), for the fixed cells at each time.
- [Radius derivatives of ball volumes as weighted boundary measures](radius-derivatives-as-boundary-measures.md), for the radius partials at $s=0$.
- [Time variation of a moving-ball union](time-variation-of-moving-ball-volumes.md) and [time variation of a moving-ball intersection](time-variation-of-moving-ball-intersection.md), for the time derivatives used in the proof of Lemma 5.

## Expansion

A good expansion records the continuity of $\sum_i K_i(s)/r_i(s)$ in $s$, with $K_i(s)$ the boundary measures for the radii $r_i(s)$, which gives the two-sided partial in $s$ and its continuity, and the continuity of the time partial of the intersection volume at times not covered by the stated intersection wall formula. Joint first differentiability is not the hypothesis used for interchanging the partials in the journal version.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §5, p. 227 (smooth motion); §6, pp. 228–229, equation (4) and Lemma 5, and p. 230, Theorem 3 (weighted boundary measures).
