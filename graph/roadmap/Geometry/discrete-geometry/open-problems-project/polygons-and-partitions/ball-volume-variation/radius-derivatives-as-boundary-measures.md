# Radius derivatives of ball volumes as weighted boundary measures

Let $m\ge 2$ and $N\ge 1$, let $c_1,\ldots,c_N\in\mathbb R^m$ be pairwise distinct, and let $r_1,\ldots,r_N>0$. Write $X_\cup$ and $X_\cap$ for the union and the common intersection of the closed balls $B(c_i,r_i)$, and let $C_i^{-}$ and $C_i^{+}$ be the untruncated nearest-point and farthest-point power cells for the weights $r_i^2$. Let $K_i$ be the $(m-1)$-dimensional surface measure of $\partial X_\cup\cap C_i^{-}$ and $K_i^{+}$ that of $\partial X_\cap\cap C_i^{+}$. With the radii $r_i(s)=\sqrt{r_i^2+s}$, the volumes of the union and of the intersection of the balls $B(c_i,r_i(s))$ have right derivatives at $s=0$ equal to

$$
\frac12\sum_{i=1}^{N}\frac{K_i}{r_i}\qquad\text{and}\qquad \frac12\sum_{i=1}^{N}\frac{K_i^{+}}{r_i}.
$$

These are the weighted $(m-1)$-dimensional surface measures of the boundary of the union and of the intersection.

## Depends on

- [Ball volumes with a common squared-radius increment](ball-volumes-with-common-squared-radius-increment.md), for $r_i(s)$ and the two volumes.
- [Nearest-point power cells](../../../../../ComputerScience/computational-geometry/voronoi-diagrams/power-diagram.md) and [farthest-point power cell](farthest-point-power-cell.md).
- [Euclidean volume](../../../../convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md), for the $m$-dimensional volumes.
- [Hausdorff measure](../../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md), for the $(m-1)$-dimensional surface measure, normalised to agree with Euclidean volume on hyperplanes, as in [Hausdorff measure and Euclidean volume](../../../../../MeasureTheory/geometric-measure-theory/euclidean-hausdorff-measure/hausdorff-measure-eq-smul-volume.md).

## Proof depends on

The source gives no proof beyond the relation $\frac{d}{ds}r_i(s)=1/(2r_i(s))$ and its property (ii) of the cells, which it calls easily verified.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §6, pp. 229–230, Theorem 3 (with equation (4), and the definition of $K_i$ and $K^i$ before it). The source states it for the derivatives at $s=0$ of the volumes along a smooth motion, at each time, with $n\ge 2$ and pairwise distinct centers, where Lemma 5 gives that the derivatives exist. Its property (ii), on which the theorem relies, is printed for the intersection with the ball $B(p_i,r_i)$; for the intersection the sphere $S(p_i,r_i)$ is needed, which is what $K_i^{+}$ here measures.
