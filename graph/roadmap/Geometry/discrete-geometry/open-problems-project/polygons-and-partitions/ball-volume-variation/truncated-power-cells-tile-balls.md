# Truncated power cells tile the union and the common intersection of balls

Let $N\ge 1$ and take pairwise distinct centers $c_1,\ldots,c_N$ in $\mathbb R^m$ with positive radii $r_1,\ldots,r_N$, and write $B_i=B(c_i,r_i)$ for the closed balls. Let $C_i^-$ be the closed nearest-point power cell and $C_i^+$ the closed farthest-point power cell of site $i$, with the squared radii as weights.

**Lemma.** Each of the two families of truncated cells

$$
\bigl\{C_i^-\cap B_i\bigr\}_{i=1}^N\quad\text{and}\quad\bigl\{C_i^+\cap B_i\bigr\}_{i=1}^N
$$

has pairwise disjoint interiors, and they cover, respectively, the union $\bigcup_{i=1}^N B_i$ and the common intersection $\bigcap_{i=1}^N B_i$ of the balls:

$$
\bigcup_{i=1}^N B_i=\bigcup_{i=1}^N\bigl(C_i^-\cap B_i\bigr),\qquad \bigcap_{i=1}^N B_i=\bigcup_{i=1}^N\bigl(C_i^+\cap B_i\bigr).
$$

This is the sense of "tiling" here: a cover by sets with pairwise disjoint interiors.

## Depends on

- [Nearest-point power cells](../../../../../ComputerScience/computational-geometry/voronoi-diagrams/power-diagram.md).
- [Farthest-point power cell](farthest-point-power-cell.md).

## Proof sketch

Write $\pi_i(x)=\|x-c_i\|^2-r_i^2$, so that $B_i=\{\pi_i\le 0\}$, $C_i^-=\{\pi_i\le \pi_j\text{ for all }j\}$ and $C_i^+=\{\pi_i\ge \pi_j\text{ for all }j\}$. Every point lies in some $C_i^-$, where $\pi_i$ is minimal, and in some $C_i^+$, where it is maximal.

If $x\in B_j$ lies in $C_i^-$, then $\pi_i(x)\le\pi_j(x)\le 0$, so $x\in B_i$; hence the union is covered, and the reverse inclusion is clear. If $x\in B_i\cap C_i^+$, then $\pi_j(x)\le\pi_i(x)\le0$ for every $j$, so $x$ lies in every ball; conversely a point of the common intersection lies in some $C_i^+$ and in $B_i$.

For $i\ne j$ the difference $\pi_i-\pi_j$ is a nonconstant affine function, since $c_i\ne c_j$. A point in the interior of both $C_i^-$ and $C_j^-$ would give $\pi_i=\pi_j$ on an open set, which is impossible; the same holds for $C_i^+$ and $C_j^+$.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §3, p. 226, property (i): the truncated nearest-point cells tile the union, and the truncated farthest-point cells tile the intersection. The source calls this and the following properties easy to check and does not define what a tiling is; this page reads it as above and gives the verification.
