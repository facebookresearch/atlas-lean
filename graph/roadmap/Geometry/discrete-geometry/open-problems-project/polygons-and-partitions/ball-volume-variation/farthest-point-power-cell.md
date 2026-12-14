# Farthest-point power cell

Let $N\ge 1$ and take centers $c_1,\ldots,c_N$ in $\mathbb R^m$ with positive radii $r_1,\ldots,r_N$. With the squared radii as weights, the closed **farthest-point power cell** $C_i^+$ consists of the points whose power with respect to site $i$ is at least their power with respect to every site:

$$
C_i^+=\{x\in\mathbb R^m:\ \|x-c_i\|^2-r_i^2\ge \|x-c_j\|^2-r_j^2\text{ for every }j\}.
$$

The inequality is reversed relative to the nearest-point power cell.

## Depends on

- [Power of a weighted site and nearest-point power cells](../../../../../ComputerScience/computational-geometry-and-graphics/proximity-and-geometric-algorithms/voronoi-diagrams/part-02/power-diagram.md).

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §3, p. 225, the definition of the extended farthest-point region $C^i$.
