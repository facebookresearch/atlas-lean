# Weak MTW implies convex injectivity domains on nonfocal manifolds

**Theorem (Figalli–Gallouët–Rifford, Theorem 1.7).** Let $(M,g)$ be a smooth compact Riemannian manifold of dimension at least two. Write $d$ for its Riemannian distance and $\exp_x$ for its exponential map at $x$. In $T_xM$, let $I_x$ be the set of velocities whose geodesics starting at $x$ minimize past time one. Assume that $M$ is nonfocal: for every $x\in M$, every $v\in\partial I_x$, and every $r\in[0,1]$, the differential $D(\exp_x)_{rv}$ is invertible.

For the cost $c(p,q)=d(p,q)^2/2$, assume weak MTW: for every $x\in M$, $v\in I_x$, and $\xi,\eta\in T_xM$ orthogonal with respect to $g_x$,

$$-\tfrac32\left.\partial_s^2\partial_t^2 c\bigl(\exp_x(t\xi),\exp_x(v+s\eta)\bigr)\right|_{s=t=0}\ge 0.$$

Then for every $x\in M$, the set $I_x$ is convex in the vector space $T_xM$.

## Depends on

- [Injectivity Domain](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/injectivity-domain.md)
- [Nonfocality at the tangent cut locus](nonfocality-at-the-tangent-cut-locus.md)

## Proof depends on

- [A lower bound for extended MTW near the injectivity domain](extended-mtw-lower-bound-near-the-injectivity-domain.md)

## Sources

- A. Figalli, Th. Gallouët and L. Rifford, *On the convexity of injectivity domains on nonfocal manifolds*, SIAM Journal on Mathematical Analysis 47 (2015), 969–1000, <https://doi.org/10.1137/140961821>. [Author's copy](https://people.math.ethz.ch/~afigalli/papers-pdf/On-the-convexity-of-injectivity-domains-on-nonfocal-manifolds.pdf), §1, equation (1.1), Definitions 1.1 and 1.5, and Theorem 1.7 (pp. 1–3); §3, Lemma 3.2 in the proof of Theorem 1.7 (pp. 8–9).
