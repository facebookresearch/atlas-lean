# An ordinary line avoiding a prescribed point

Let $P\subseteq\mathbb{R}^2$ be a finite set of $n\ge 2$ points. Assume $P$ is a magic configuration: it admits positive real weights on its points whose sum on every affine line determined by two distinct points of $P$ is $1$. Suppose no affine line contains at least $n-1$ points of $P$. Then for every $p\in P$ there is an affine line not passing through $p$ that contains exactly two points of $P$.

## Depends on

- [Magic configurations of weighted planar points](../magic-configurations-of-weighted-planar-points.md)
- [Ordinary lines of a finite planar point set](../../../../part-04/growth-of-the-number-of-ordinary-lines/ordinary-lines.md)

## Proof depends on

- [Kelly–Moser lower bound for ordinary lines](kelly-moser-affine-ordinary-line-bound.md), applied to $P\setminus\{p\}$ and $P$.

## Expansion

In §1 (p. 4), Ackerman et al. argue by contradiction. Fix $p\in P$ and suppose that every ordinary line of $P$ passes through $p$. Apply Kelly–Moser to $P\setminus\{p\}$ to get at least $3(n-1)/7$ ordinary lines of the smaller set. All these lines must pass through $p$. The authors then bound the number of points other than $p$ lying on ordinary lines of $P$ through $p$ by $(n-1)/7$. Since all ordinary lines of $P$ pass through $p$ under the supposition, the bound contradicts Kelly–Moser for $P$.

Derived here, not stated by the cited sources: Write $Q=P\setminus\{p\}$. Neither $Q$ nor $P$ is collinear: a line containing $Q$ would contain $n-1$ points of $P$. An ordinary line of $Q$ avoiding $p$ would still meet $P$ in exactly two points. Thus every ordinary line of $Q$ passes through $p$ under the supposition. If $m$ is the number of these lines, their intersections with $Q$ are disjoint pairs, since two distinct lines through $p$ share no other point. The resulting $2m$ points are unavailable as endpoints of ordinary lines of $P$ through $p$: the line from any of these points to $p$ already contains three points of $P$. Each ordinary line of $P$ has one other point besides $p$, and that point determines the line together with $p$. Thus the number $t$ of ordinary lines of $P$ satisfies

$$
\frac{3n}{7}\le t\le n-1-2m\le\frac{n-1}{7}<\frac{3n}{7},
$$

where the first and third inequalities use the bound on $P$ and on $Q$, respectively.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, §1: the definition of a magic configuration (p. 3), and the definition of an ordinary line and the claim following the invocation of Sylvester–Gallai (p. 4).
