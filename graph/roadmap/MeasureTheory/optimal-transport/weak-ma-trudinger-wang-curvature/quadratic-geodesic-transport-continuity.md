# Transport continuity for the quadratic geodesic cost

**Definition (Figalli–Gallouët–Rifford, Definition 1.2).** Let $M$ be a smooth compact connected Riemannian manifold without boundary of dimension at least two, with geodesic distance $d$. Define $c:M\times M\to\mathbb{R}$ by $c(x,y)=d(x,y)^2/2$. For Borel probability measures $\mu,\nu$ on $M$, an optimal map from $\mu$ to $\nu$ for $c$ is a Borel measurable map $T:M\to M$ with pushforward $T_\#\mu=\nu$ that minimizes

$$\int_M c(x,T(x))\,d\mu(x)$$

among all Borel measurable maps $S:M\to M$ with $S_\#\mu=\nu$. The manifold has the transport continuity property if, for every pair $\mu,\nu$ with Riemannian-volume densities bounded below by positive constants and above by finite constants almost everywhere, an optimal map from $\mu$ to $\nu$ for $c$ agrees with a continuous map $M\to M$ outside a set of zero Riemannian volume.

## Depends on

- [Existence and uniqueness for the quadratic geodesic Monge problem](quadratic-geodesic-monge-existence-uniqueness.md)

## Sources

- A. Figalli, Th. Gallouët and L. Rifford, *On the convexity of injectivity domains on nonfocal manifolds*, SIAM Journal on Mathematical Analysis 47 (2015), 969–1000, <https://doi.org/10.1137/140961821>. Section 1, Definition 1.2 and the preceding definition of the Monge problem.
