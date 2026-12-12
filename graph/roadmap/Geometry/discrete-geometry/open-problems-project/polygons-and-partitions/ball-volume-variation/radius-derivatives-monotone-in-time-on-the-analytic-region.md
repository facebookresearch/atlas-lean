# The sign of the mixed partials for an expanding motion

Let $m\ge 2$ and $N\ge 1$. Let $c(t)$ be a real-analytic motion of $N$ centers in $\mathbb R^m$ on $[0,1]$, pairwise distinct at every time, with fixed positive base radii $r_i$, and let $U_m(t;s)$ and $I_m(t;s)$ be the union and common-intersection volumes with the common squared-radius increment $s>0$. Let $d_{ij}(t)=\|c_i(t)-c_j(t)\|$. Let $(t,s)$ be a pair as in [Interchanging partials of moving-ball volumes](interchanging-partials-of-moving-ball-volumes.md): at the interior time $t$ the combinatorial types of the nearest-point and farthest-point untruncated power cells are constant on an open interval about $t$, and no sphere with center $c_i(t)$ and radius $r_i(s)$ is tangent to a face of either untruncated cell for that label. Suppose every distance $d_{ij}(t)$ is nondecreasing in $t$. If every nonempty closed nearest-point power cell at time $t$ has nonempty interior in $\mathbb R^m$, then

$$
\frac{\partial^2}{\partial t\,\partial s}U_m(t;s)\ge 0,
$$

and, if every nonempty closed farthest-point power cell at time $t$ has nonempty interior in $\mathbb R^m$, then

$$
\frac{\partial^2}{\partial t\,\partial s}I_m(t;s)\le 0 .
$$

## Depends on

- [Ball volumes with a common squared-radius increment](ball-volumes-with-common-squared-radius-increment.md).
- [Interchanging partials of moving-ball volumes](interchanging-partials-of-moving-ball-volumes.md), for the pairs $(t,s)$.

## Proof depends on

- [Mixed time and radius partials of the moving-ball volumes](mixed-radius-time-partials-of-ball-volumes.md).
- [Truncated power walls grow with the truncation radius](nesting-of-truncated-power-walls.md), for both closed-cell inclusions in Bezdek–Connelly's Lemma 2, and [monotonicity of measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md), for the corresponding wall measures.

## Remarks

**The source's claims beyond the statement above.**

Bezdek and Connelly, §6, after Lemma 6 (journal p. 229), give the global monotonicity in $t$ of the two radius derivatives for an expanding motion, for all $t$ in $[0,1]$ and all $s>0$, without the nonempty-interior hypotheses added above.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §6, p. 229, Lemma 6 and the sentence after its two formulas.
