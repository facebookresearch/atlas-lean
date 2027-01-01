# The fundamental lemma for the unit elements in cyclic base change

Let $E/F$ be an unramified extension of non-archimedean local fields of characteristic zero, with $\sigma$ a generator of its Galois group, and let $n\ge1$. Give $\mathrm{GL}_n(E)$ and $\mathrm{GL}_n(F)$ the Haar measures for which $\mathrm{GL}_n(\mathcal O_E)$ and $\mathrm{GL}_n(\mathcal O_F)$ have volume one. Let $\phi_0$ and $f_0$ be the characteristic functions of these two subgroups, which are the unit elements of the spherical Hecke algebras. Then $\phi_0$ and $f_0$ are associated: for every $\gamma\in\mathrm{GL}_n(F)$ with $n$ distinct eigenvalues,

$$
O_\gamma(f_0)=
\begin{cases}
TO_{\delta,\sigma}(\phi_0) & \text{if }\gamma\in\mathcal N\delta\text{ for some }\delta\in\mathrm{GL}_n(E),\\
0 & \text{if }\gamma\text{ is not a norm},
\end{cases}
$$

with the same Haar measure on the $\sigma$-centralizer of $\delta$ and on the centralizer of $\gamma$ under their identification.

This is the case of the unit element in the [fundamental lemma for spherical Hecke functions](spherical-fundamental-lemma.md), and it is an input to the proof of the general case.

## Depends on

- [Twisted orbital integrals on GLₙ](twisted-orbital-integrals-on-gl-n.md)
- [The norm map on GLₙ for a cyclic extension](norm-map-on-gl-n-for-a-cyclic-extension.md)
- [Orbital integrals, stable orbital integrals, and Shalika germ expansion](../../trace-formula-shimura-and-global-langlands/orbital-integrals-and-shalika-germs.md), for ordinary orbital integrals

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Annals of Mathematics Studies 120, Princeton University Press, 1989,
  <https://www.claymath.org/library/cw/arthur/pdf/30.pdf>, Chapter 1, §4, Proposition 4.9, p. 42, with the identity and the measures of Theorem 4.5, pp. 39–40; Arthur and Clozel credit the result to R. E. Kottwitz.
