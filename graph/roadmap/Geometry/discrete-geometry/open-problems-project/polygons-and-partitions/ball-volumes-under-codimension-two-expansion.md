# Ball volumes under expansion in two extra dimensions

Let $n\geq1$ and $N\geq1$. Identify $\mathbb R^n$ with $\mathbb R^n\times\{0\}$ in $\mathbb R^{n+2}$. Let $p=(p_i)_{i=1}^N$ and $q=(q_i)_{i=1}^N$ be in the flat subspace and let $r_i\geq0$ be fixed for each label. Assume that a continuous motion in $\mathbb R^{n+2}$ takes the centers from $p$ to $q$, that each pairwise distance is nondecreasing along it, and that all the coordinates are analytic except at finitely many parameter values.

Write $B_n(x,r)$ for a closed ball **in the original subspace**. Its $n$-dimensional volume satisfies the following union and intersection comparisons:

$$
\begin{aligned}
\operatorname{Vol}_n\!\left(\bigcup_{i=1}^N B_n(p_i,r_i)\right)
&\leq \operatorname{Vol}_n\!\left(\bigcup_{i=1}^N B_n(q_i,r_i)\right),\\
\operatorname{Vol}_n\!\left(\bigcap_{i=1}^N B_n(p_i,r_i)\right)
&\geq \operatorname{Vol}_n\!\left(\bigcap_{i=1}^N B_n(q_i,r_i)\right).
\end{aligned}
$$

The motion may leave the subspace; the endpoint volumes do not use the ambient dimension. The theorem assumes such a motion rather than asserting that an arbitrary expansion admits one in two extra dimensions.

## Depends on

- [Endpoint contractions of labeled centers](endpoint-contractions-of-labeled-centers.md), for the pairwise distance comparison, and its strengthened version along a piecewise-analytic path.
- [Euclidean volume](../../../convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md) in the original dimension.

## Proof depends on

- [Monotonicity of ball radius derivatives under analytic expansion](ball-volume-variation/monotonicity-of-ball-radius-derivatives.md), applied in the ambient space on the analytic intervals. Within an interval, coincident centers that stay together can be represented by the largest of their radii for the union and by the smallest for the intersection. At the interval endpoints the comparisons pass by continuity, as in the source's proof of Theorem 1.
- [Squared-radius variation for centers in a flat subspace](squared-radius-variation-for-flat-center-configurations.md), applied at the two flat endpoint configurations, to turn the derivative comparisons into lower-dimensional volume comparisons. For positive radii, take the common squared-radius increment down to zero to get the fixed-radius inequalities.

To include zero radii, apply the positive-radius comparison with squared radii $r_i^2+a$ for $a>0$. As $a\downarrow0$, the bounded unions and intersections decrease to the corresponding fixed-radius sets, so continuity from above of volume gives the same comparisons.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://doi.org/10.1515/crll.2002.101), J. reine angew. Math. 553 (2002), 221–236, §1, inequalities (1) and (2), §3, Theorem 1, p. 223, and the proof in §7, p. 231.
