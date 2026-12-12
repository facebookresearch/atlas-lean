# Power cells do not depend on a common squared-radius increment

Let $m\ge 2$, let $c_1,\ldots,c_N\in\mathbb R^m$ be pairwise distinct, and let $r_1,\ldots,r_N>0$. For $s\ge 0$ put $r_i(s)=\sqrt{r_i^2+s}$, and write $C_i^{-}(s)$ and $C_i^{+}(s)$ for the closed nearest-point and farthest-point power cells of the centers $c_i$ with the weights $r_i(s)^2$. Then $C_i^{-}(s)=C_i^{-}(0)$ and $C_i^{+}(s)=C_i^{+}(0)$ for every $s\ge 0$ and every $i$. The cells here are the untruncated ones, without intersection with a ball.

## Depends on

- [Ball volumes with a common squared-radius increment](ball-volumes-with-common-squared-radius-increment.md), for the radii $r_i(s)$.
- [Nearest-point power cells](../../../../../ComputerScience/computational-geometry/voronoi-diagrams/power-diagram.md).
- [Farthest-point power cell](farthest-point-power-cell.md).

## Proof depends on

The proof uses only that $r_i(s)^2-r_j(s)^2=r_i^2-r_j^2$ does not depend on $s$.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §6, p. 228, the last clause of the statement of Lemma 5 (for fixed $t$ the extended nearest-point and farthest-point Voronoi cells are constant) and the first paragraph of its proof (the cells $C_i$ and $C^i$ are constant as functions of $s$), and the definition of the cells in §3, p. 225. The source states this at each fixed time $t$ for a smooth motion of the centers.
