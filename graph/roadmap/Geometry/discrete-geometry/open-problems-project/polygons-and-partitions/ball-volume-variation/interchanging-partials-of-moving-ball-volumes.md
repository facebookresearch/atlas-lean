# Interchanging partials of moving-ball volumes

Let $m\ge 2$ and $N\ge 1$. Let $c(t)$ be a real-analytic motion of $N$ centers in $\mathbb R^m$ on $[0,1]$, pairwise distinct at every time, with fixed positive base radii $r_i$. Consider the ball volumes $U_m(t;s)$ and $I_m(t;s)$ with the common squared-radius increment $s>0$. At an interior time $0<t<1$, suppose that the combinatorial types of the nearest-point and farthest-point untruncated power cells are constant on an open interval about $t$, and that none of the spheres with centers $c_i(t)$ and radii $r_i(s)$ is tangent to a face of either untruncated cell for that label. At such a pair $(t,s)$, the two mixed partial derivatives agree for each of $U_m$ and $I_m$.

## Depends on

- [Ball volumes with a common squared-radius increment](ball-volumes-with-common-squared-radius-increment.md).
- [Combinatorial type of a labeled power diagram](combinatorial-type-of-a-labeled-power-diagram.md).
- [A sphere tangent to a face of a power cell](sphere-tangent-to-a-cell-face.md).
- [Nearest-point power cells](../../../../../ComputerScience/computational-geometry/voronoi-diagrams/power-diagram.md).
- [Farthest-point power cell](farthest-point-power-cell.md).

## Proof depends on

- [The region of joint analyticity of moving-ball volumes](joint-analyticity-region-of-moving-ball-volumes.md), where the two hypotheses hold and both volumes are jointly analytic.
- [Regularity under common squared-radius variation](regularity-under-squared-radius-variation.md), for the independence of the untruncated cells from $s$.
- [Extending smooth germs](../../../../../Analysis/calculus-in-normed-spaces/exists-cont-diff-eventually-eq.md) and [symmetry of mixed partial derivatives](../../../../../Analysis/real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md), for the interchange on the open region of joint analyticity.

## Proof sketch

The hypotheses say exactly that $(t,s)$ lies in the
[region of joint analyticity](joint-analyticity-region-of-moving-ball-volumes.md): the
combinatorial type is constant on an open interval about $t$, and no sphere $S(c_i(t),r_i(s))$
is tangent to a face of either cell. On that region both $U_m$ and $I_m$ are real-analytic in
$t$ and $s$ jointly, hence twice continuously differentiable there, so their mixed partial
derivatives agree.

The region is described without reference to the continuous differentiability of
[Lemma 5](regularity-under-squared-radius-variation.md), which holds at every $(t,s)$ for a
smooth motion: the interchange needs the stronger regularity, and the two conditions above are
where it holds.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §3, p. 225 (cells), and §6, pp. 228–229, the definition of the radius parameter, the discussion defining the open region $U$ after Lemma 5, and the paragraph preceding Lemma 6.
