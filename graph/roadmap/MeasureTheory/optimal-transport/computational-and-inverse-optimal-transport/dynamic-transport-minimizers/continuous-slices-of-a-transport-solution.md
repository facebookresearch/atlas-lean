# Continuous slices of a transport solution

Let $(\rho,m,\mu)\in D$ with $\rho=dt\otimes\rho_t\ge0$, $m=v\rho$, $\mu=g\rho$ and $\int_X(|v|+|g|)\,d\rho<\infty$ for measurable $v,g$. The slices have a nonnegative narrowly continuous representative $\widetilde\rho_t$ on $[0,1]$: pairing with any element of $C(\overline\Omega)$ gives a continuous function of time. For $\phi$ restricted from a $C^1$ function on a neighborhood of $[0,1]\times\overline\Omega$ (not required to vanish at either endpoint in this interval identity) and $0\le s\le t\le1$,

$$
\int_s^t\int_{\overline\Omega}(\partial_r\phi+\nabla_x\phi\cdot v+\phi g)\,d\rho_r\,dr
=\int\phi(t,x)\,d\widetilde\rho_t-\int\phi(s,x)\,d\widetilde\rho_s.
$$

## Depends on

- [Transport energy with a source](transport-energy-with-a-source.md)
- [Disintegration and the mass balance](disintegration-and-the-mass-balance.md)

## Proof depends on

None.

## Expansion

Construct the representative from scalar test integrals and justify the identity at all pairs of times, including the endpoints.

## Sources

- K. Bredies and S. Fanzon, [*An optimal transport approach for solving dynamic inverse problems in spaces of measures*](https://www.numdam.org/item/10.1051/m2an/2020056.pdf), ESAIM: M2AN 54 (2020), Definition 2.3, Proposition 2.4 and (2.3)–(2.4), p. 2358.
