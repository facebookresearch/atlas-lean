# Transport energy with a source

Let $\Omega\subset\mathbb R^d$ be a bounded open domain, $d\ge 1$, and set $X=(0,1)\times\overline\Omega$. Write $\mathcal M$ for finite Radon measures, signed unless specified. A triple $u=(\rho,m,\mu)$ on $X$ consists of a density measure, a vector momentum measure with values in $\mathbb R^d$ and a scalar source measure. The constraint $u\in D$ means

$$
\int_X \partial_t\phi\,d\rho+\int_X\nabla_x\phi\cdot dm+\int_X\phi\,d\mu=0
\qquad(\phi=\psi|_X,\ \psi\in C_c^\infty((0,1)\times\mathbb R^d)).
$$

These ambient tests vanish near the time endpoints but need not vanish on the spatial boundary. This imposes zero flux but no endpoint data. For $0<\delta\le\infty$ the energy $B_\delta(u)$ is infinite unless $\rho\ge 0$, $m=v\rho$ and $\mu=g\rho$ with measurable densities. In that case it is

$$
B_\delta(u)=\tfrac12\int_X (|v|^2+\delta^2|g|^2)\,d\rho.
$$

At $\delta=\infty$ the source integrand is zero for $g=0$ and infinite otherwise.

## Depends on

None.

## Proof depends on

None.

## Sources

- K. Bredies and S. Fanzon, [*An optimal transport approach for solving dynamic inverse problems in spaces of measures*](https://www.numdam.org/item/10.1051/m2an/2020056.pdf), ESAIM: M2AN 54 (2020), Definition 2.1 and (2.2), p. 2357 (constraint); (2.5)–(2.6), Definition 2.5 and Proposition 2.6, pp. 2358–2359 (energy and infinite parameter).
