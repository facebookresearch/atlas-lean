# Mixed time and radius partials of the moving-ball volumes

Let $m\ge 2$ and $N\ge 1$. Let $c(t)$ be a real-analytic motion of $N$ centers in $\mathbb R^m$ on $[0,1]$, pairwise distinct at every time, with fixed positive base radii $r_i$, and let $U_m(t;s)$ and $I_m(t;s)$ be the union and common-intersection volumes with the common squared-radius increment $s>0$. Let $d_{ij}(t)=\|c_i(t)-c_j(t)\|$. Let $(t,s)$ be a pair as in [Interchanging partials of moving-ball volumes](interchanging-partials-of-moving-ball-volumes.md): at the interior time $t$ the combinatorial types of the nearest-point and farthest-point untruncated power cells are constant on an open interval about $t$, and no sphere with center $c_i(t)$ and radius $r_i(s)$ is tangent to a face of either untruncated cell for that label. Write $W_{ij}^{-}(c_i(t),r_i(s))$ and $W_{ij}^{+}(c_i(t),r_i(s))$ for the truncated nearest-point and farthest-point walls. If every nonempty closed nearest-point power cell at time $t$ has nonempty interior in $\mathbb R^m$, then

$$
\frac{\partial^2}{\partial t\,\partial s}U_m(t;s)=\sum_{1\le i<j\le N} d_{ij}'(t)\,\frac{\partial}{\partial s}\operatorname{Vol}_{m-1}\bigl(W_{ij}^{-}(c_i(t),r_i(s))\bigr).
$$

If every nonempty closed farthest-point power cell at time $t$ has nonempty interior in $\mathbb R^m$, then

$$
\frac{\partial^2}{\partial t\,\partial s}I_m(t;s)=-\sum_{1\le i<j\le N} d_{ij}'(t)\,\frac{\partial}{\partial s}\operatorname{Vol}_{m-1}\bigl(W_{ij}^{+}(c_i(t),r_i(s))\bigr),
$$

where $\operatorname{Vol}_{m-1}$ is the Euclidean volume in the equal-power hyperplane.

## Depends on

- [Ball volumes with a common squared-radius increment](ball-volumes-with-common-squared-radius-increment.md).
- [Truncated walls of power cells](truncated-walls-of-power-cells.md).
- [Interchanging partials of moving-ball volumes](interchanging-partials-of-moving-ball-volumes.md), for the pairs $(t,s)$.

## Proof depends on

- [Time variation of a moving-ball union](time-variation-of-moving-ball-volumes.md) and [time variation of a moving-ball intersection](time-variation-of-moving-ball-intersection.md), with the walls and hypotheses stated on each page.
- [Interchanging partials of moving-ball volumes](interchanging-partials-of-moving-ball-volumes.md).
- [Regularity under common squared-radius variation](regularity-under-squared-radius-variation.md).

## Remarks

**The source's claims beyond the statement above.**

Bezdek and Connelly, §6, Lemma 6 (journal p. 229), for an analytic motion and $(t,s)$ in the set $U$ they define: "$\frac{\partial^2}{\partial t\partial s}V_n(t,s)=\sum_{1\le i<j\le N} d_{ij}'\frac{\partial}{\partial s}\operatorname{Vol}_{n-1}[W_{ij}(p_i(t),r_i(s))]$" and "$\frac{\partial^2}{\partial t\partial s}V^n(t,s)=\sum_{1\le i<j\le N} -d_{ij}'\frac{\partial}{\partial s}\operatorname{Vol}_{n-1}[W^{ij}(p_i(t),r_i(s))]$". The source states these without a hypothesis on the interiors of the closed power cells; the statement above adds the nonempty-interior hypotheses.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §5, pp. 227–228, Theorem 2, and §6, p. 229, Lemma 6 and the paragraph before it, whose proof reads "The formula for the mixed partial derivatives follows from Theorem 2, and the definition of the set $U$."
