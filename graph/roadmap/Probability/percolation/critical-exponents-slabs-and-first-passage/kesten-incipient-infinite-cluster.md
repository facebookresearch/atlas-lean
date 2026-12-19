# Kesten's incipient infinite cluster

Critical planar percolation conditioned on connecting the origin to distance $n$ converges, as $n\to\infty$, to a limit measure on configurations with an infinite cluster of zero density.

**Theorem (Kesten's incipient infinite cluster).** For bond percolation on $\mathbb Z^2$ at $p_c=\tfrac12$, let $\Pr_n=\Pr_{1/2}(\,\cdot\mid0\leftrightarrow\partial B(n))$. For every event $E$ depending on the states of finitely many edges, the limit $\nu(E)=\lim_{n\to\infty}\Pr_n(E)$ exists and defines a probability measure $\nu$ on configurations, the incipient infinite cluster measure; moreover $\nu(E)=\lim_{p\downarrow1/2}\Pr_p(E\mid0\leftrightarrow\infty)$. Under $\nu$ the open cluster of the origin is almost surely infinite, and the expected number of its vertices in $B(m)$ is of order $m^2\Pr_{1/2}(0\leftrightarrow\partial B(m))$.

## Expansion

Use RSW-based quasi-multiplicativity of one-arm events and the existence of open circuits in annuli to show that the influence of the configuration far away on local events decays. Construct a coupling of the conditioned measures for different n through the innermost open circuit separating scales, giving a Cauchy property. Show the same limit for p decreasing to p_c via comparison of arm events below the correlation length, and compute cluster volume through arm estimates.

## Depends on

- [Kesten's theorem](../phase-transition/critical-probability-of-the-square-lattice/pc-two-eq-half.md)
- [No infinite cluster at $p = 1/2$ on $\mathbb{Z}^2$](../phase-transition/critical-probability-of-the-square-lattice/theta-two-half-eq-zero.md)

## Proof depends on

- [Russo–Seymour–Welsh theorem, two-sided form](../crossings/russo-seymour-welsh-theory/russo-seymour-welsh-bounds-for-critical-bond-per/rsw-box-crossing-two-sided.md)
- [FKG inequality](../../correlation-inequalities/harris-fkg-bk/fkg-and-holley-inequalities/fkg-inequality.md)

## Sources

- H. Kesten, The incipient infinite cluster in two-dimensional percolation, Probability Theory and Related Fields 73 (1986), 369-394, <https://doi.org/10.1007/BF00776239>.
