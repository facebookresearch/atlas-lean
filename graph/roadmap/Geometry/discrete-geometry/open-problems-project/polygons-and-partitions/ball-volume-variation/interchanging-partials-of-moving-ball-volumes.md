# Interchanging partials of moving-ball volumes

Let $m\ge 2$ and $N\ge 1$. Let $c(t)$ be a real-analytic motion of $N$ centers in $\mathbb R^m$ on $[0,1]$, pairwise distinct at every time, with fixed positive base radii $r_i$. Consider the ball volumes $U_m(t;s)$ and $I_m(t;s)$ with the common squared-radius increment $s>0$. At an interior time $0<t<1$, suppose that the combinatorial types of the nearest-point and farthest-point untruncated power cells are constant on an open interval about $t$, and that none of the spheres with centers $c_i(t)$ and radii $r_i(s)$ is tangent to a face of either untruncated cell for that label. At such a pair $(t,s)$, the two mixed partial derivatives agree for each of $U_m$ and $I_m$.

## Depends on

- [Ball volumes with a common squared-radius increment](ball-volumes-with-common-squared-radius-increment.md).
- [Nearest-point power cells](../../../../../ComputerScience/computational-geometry-and-graphics/proximity-and-geometric-algorithms/voronoi-diagrams/part-02/power-diagram.md).
- [Farthest-point power cell](farthest-point-power-cell.md).

## Proof depends on

- [Regularity under common squared-radius variation](regularity-under-squared-radius-variation.md), for the independence of the untruncated cells from $s$.
- [Extending smooth germs](../../../../../Analysis/calculus-in-normed-spaces/exists-cont-diff-eventually-eq.md) and [symmetry of mixed partial derivatives](../../../../../Analysis/real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md), for the interchange on the open region of joint analyticity.

## Expansion

Link definition pages for faces of a power cell, the combinatorial type of the labeled power diagrams, and tangency of a sphere to a face, including lower-dimensional faces. Give the joint analyticity argument preceding Lemma 6: identify the constant-combinatorial-type regions and the volumes obtained by coning over truncated walls away from face tangencies. Record the resulting region of validity of the mixed-partial interchange independently of the first-derivative continuity in Lemma 5.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §3, p. 225 (cells), and §6, pp. 228–229, the definition of the radius parameter, the discussion defining the open region $U$ after Lemma 5, and the paragraph preceding Lemma 6.
