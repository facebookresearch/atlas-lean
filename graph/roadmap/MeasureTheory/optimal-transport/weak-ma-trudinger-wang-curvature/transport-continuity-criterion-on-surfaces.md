# Transport continuity criterion on Riemannian surfaces

**Theorem (Figalli–Gallouët–Rifford, Theorem 1.4).** Let $M$ be a smooth compact connected Riemannian manifold without boundary of dimension two, with geodesic distance $d$, and define $c:M\times M\to\mathbb{R}$ by $c(x,y)=d(x,y)^2/2$. For $x\in M$, let $T_xM$ be the tangent space at $x$, let $g_x$ be its Riemannian inner product with induced norm $\|\cdot\|_x$, and let $\exp_x:T_xM\to M$ be the Riemannian exponential. Set

$$I_x=\{v\in T_xM:\exists a>1,\ d(x,\exp_x(av))=a\|v\|_x\}.$$

Then $M$ has the transport continuity property for $c$ if and only if every $I_x$ is convex and $M$ satisfies weak MTW. Here transport continuity means that whenever Borel probability measures $\mu,\nu$ on $M$ have Riemannian-volume densities bounded below by positive constants and above by finite constants almost everywhere, a Borel measurable map $T:M\to M$ minimizing the $c$-cost among Borel measurable maps with pushforward $T_\#\mu=\nu$ agrees with a continuous map outside a set of zero Riemannian volume. Weak MTW means that for every $x\in M$, $v\in I_x$, and $\xi,\eta\in T_xM$ with $g_x(\xi,\eta)=0$, the following inequality holds, with real parameters $s,t$ near zero:

$$-\frac32\left.\partial_s^2\partial_t^2 c(\exp_x(t\xi),\exp_x(v+s\eta))\right|_{s=t=0}\ge 0.$$

## Depends on

- [Transport continuity for the quadratic geodesic cost](quadratic-geodesic-transport-continuity.md)

## Sources

- A. Figalli, Th. Gallouët and L. Rifford, *On the convexity of injectivity domains on nonfocal manifolds*, SIAM Journal on Mathematical Analysis 47 (2015), 969–1000, <https://doi.org/10.1137/140961821>. Section 1, Theorem 1.4; the opening definition of the injectivity domain, equation (1.1), and Definitions 1.1 and 1.2 give the conventions.
