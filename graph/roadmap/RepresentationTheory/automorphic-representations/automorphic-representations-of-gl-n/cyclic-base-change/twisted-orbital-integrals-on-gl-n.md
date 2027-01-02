# Twisted orbital integrals on GLₙ

Let $E/F$ be a cyclic extension of non-archimedean local fields of characteristic zero, with $\sigma$ a generator of its Galois group, and let $n\ge1$. Let $\delta\in\mathrm{GL}_n(E)$ be *$\sigma$-regular*: its [norm](norm-map-on-gl-n-for-a-cyclic-extension.md) $\mathcal N\delta$ is the class of an element $\gamma\in\mathrm{GL}_n(F)$ with $n$ distinct eigenvalues. The *$\sigma$-centralizer* of $\delta$ is

$$
G_{\delta,\sigma}(F)=\{g\in\mathrm{GL}_n(E): g^{-1}\delta\,\sigma(g)=\delta\}.
$$

It is the group of $F$-points of a torus over $F$ that is canonically isomorphic to the centralizer $G_\gamma$ of $\gamma$; when $N\delta=\gamma$ lies in $\mathrm{GL}_n(F)$, the two groups of $F$-points are equal.

Fix a Haar measure $dg$ on $\mathrm{GL}_n(E)$ and a Haar measure $dt$ on $G_{\delta,\sigma}(F)$. The *twisted orbital integral* at $\delta$ of a locally constant, compactly supported function $\phi:\mathrm{GL}_n(E)\to\mathbb C$ is

$$
TO_{\delta,\sigma}(\phi)=\int_{G_{\delta,\sigma}(F)\backslash\mathrm{GL}_n(E)}\phi\bigl(g^{-1}\delta\,\sigma(g)\bigr)\,\frac{dg}{dt}.
$$

When it is compared with an ordinary orbital integral at $\gamma$, the measure $dt$ is transported to $G_\gamma(F)$ by the isomorphism above.

## Depends on

- [The norm map on GLₙ for a cyclic extension](norm-map-on-gl-n-for-a-cyclic-extension.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Mathematics Studies 120, Princeton University Press, 1989,
  <https://www.claymath.org/library/cw/arthur/pdf/30.pdf>, Chapter 1, §1, pp. 8–9 (regular and $\sigma$-regular elements), and §3, p. 20 (the $\sigma$-centralizer, the twisted orbital integral and the choice of measures).
