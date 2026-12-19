# A time modulus from transport energy

Let $(\rho,m,\mu)\in D$, $\rho=dt\otimes\rho_t$ with narrowly continuous nonnegative slices, $m=v\rho$ and $\mu=g\rho$ for measurable $v,g$. If $E=\int_X(|v|^2+|g|^2)\,d\rho<\infty$, put $C=4(\min_t\rho_t(\overline\Omega)+E)$. Then $\max_t\rho_t(\overline\Omega)\le C$, and for $0\le s\le t\le1$ and $\phi\in C^1(\overline\Omega)$,

$$
\left|\int\phi\,d(\rho_t-\rho_s)\right|\le\|\phi\|_{C^1}\sqrt{2CE}\,|t-s|^{1/2}.
$$

Here $C^1(\overline\Omega)$ uses restrictions of ambient $C^1$ functions with norm $\|\phi\|_{C^1}=\sup_{\overline\Omega}|\phi|+\sup_{\overline\Omega}|\nabla\phi|$, with Euclidean gradient length.

## Depends on

- [Transport energy with a source](transport-energy-with-a-source.md)

## Proof depends on

- [Continuous slices of a transport solution](continuous-slices-of-a-transport-solution.md): the time-interval identity.

## Sources

- K. Bredies and S. Fanzon, [*An optimal transport approach for solving dynamic inverse problems in spaces of measures*](https://www.numdam.org/item/10.1051/m2an/2020056.pdf), ESAIM: M2AN 54 (2020), Appendix A.2, Lemma A.2, p. 2375.
