# Smooth transfer for cyclic base change on GLₙ

Let $E/F$ be a cyclic extension of non-archimedean local fields of characteristic zero, with $\sigma$ a generator of its Galois group, and let $n\ge1$. Fix Haar measures on $\mathrm{GL}_n(E)$ and $\mathrm{GL}_n(F)$, and corresponding measures on $\sigma$-centralizers and centralizers as for [twisted orbital integrals](twisted-orbital-integrals-on-gl-n.md). Call locally constant, compactly supported functions $\phi$ on $\mathrm{GL}_n(E)$ and $f$ on $\mathrm{GL}_n(F)$ *associated* if, for every $\gamma\in\mathrm{GL}_n(F)$ with $n$ distinct eigenvalues,

$$
O_\gamma(f)=
\begin{cases}
TO_{\delta,\sigma}(\phi) & \text{if }\gamma\in\mathcal N\delta\text{ for some }\delta\in\mathrm{GL}_n(E),\\
0 & \text{if }\gamma\text{ is not a norm}.
\end{cases}
$$

1. Every locally constant, compactly supported $\phi$ on $\mathrm{GL}_n(E)$ is associated with some locally constant, compactly supported $f$ on $\mathrm{GL}_n(F)$.
2. Conversely, every such $f$ with $O_\gamma(f)=0$ for all $\gamma$ with $n$ distinct eigenvalues that are not norms is associated with some such $\phi$.

## Depends on

- [Twisted orbital integrals on GLₙ](twisted-orbital-integrals-on-gl-n.md)
- [The norm map on GLₙ for a cyclic extension](norm-map-on-gl-n-for-a-cyclic-extension.md)
- [Orbital integrals, stable orbital integrals, and Shalika germ expansion](../../trace-formula-shimura-and-global-langlands/orbital-integrals-and-shalika-germs.md), for ordinary orbital integrals

## Proof depends on

- [Orbital integrals, stable orbital integrals, and Shalika germ expansion](../../trace-formula-shimura-and-global-langlands/orbital-integrals-and-shalika-germs.md)

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Mathematics Studies 120, Princeton University Press, 1989,
  <https://www.claymath.org/library/cw/arthur/pdf/30.pdf>, Chapter 1, §3, Proposition 3.1, p. 20, proved on pp. 21–26; the word associated is defined on p. 26.
