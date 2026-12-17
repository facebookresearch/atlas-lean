# Tempered Boltzmann solutions and the renormalized-solution bridge

For a measurable function $g=g(t,x,v)$, define its pullback along free-transport characteristics by

$$
g^\#(t,x,v)=g(t,x+tv,v).
$$

Let $f=f(t,x,v)$ and $f^0=f^0(x,v)$ be nonnegative measurable functions. The function $f$ is a *tempered solution* of the Boltzmann equation with initial datum $f^0$ if, for almost every $(x,v)$,

$$
Q^\pm(f,f)^\#(\mathord\cdot,x,v)\in L^1_{\mathrm{loc}}(\mathbb{R}_+)
$$

and, for every $t\ge0$,

$$
f^\#(t,x,v)
=
f^0(x,v)+\int_0^t Q(f,f)^\#(s,x,v)\,ds.
$$

Write

$$
T=\partial_t+v\cdot\nabla_x.
$$

Now suppose $f\ge0$ and

$$
f\in L^1\big((0,T_0)\times\mathbb{R}^d_x\times\mathbb{R}^d_v\big)
\qquad\text{for every }T_0>0.
$$

If

$$
\frac{Q^+(f,f)}{1+f},\ \frac{Q^-(f,f)}{1+f}
\in L^1_{\mathrm{loc}}(\mathbb{R}_+\times\mathbb{R}^d_x\times\mathbb{R}^d_v)
$$

and

$$
T\log(1+f)=\frac{Q(f,f)}{1+f}
$$

in the sense of distributions, then $f$ is a tempered solution with initial datum $f(0)$.

Conversely, if $f$ is a tempered solution and the two normalized gain and loss terms above are locally integrable, then $f$ is a renormalized solution.

In particular, every renormalized solution is tempered, and the logarithmic renormalization together with local integrability of the normalized gain and loss terms suffices to recover the full renormalized formulation.

## Depends on

- [Gérard's Boltzmann collision operator and entropy production](gerard-boltzmann-collision-operator-and-entropy-production.md): the gain and loss terms
- [Renormalized solutions of the inhomogeneous Boltzmann equation](diperna-lions-renormalized-solution-definition.md): the target solution concept

## Proof depends on

None.

## Sources

- P. Gérard, "Solutions globales du problème de Cauchy pour l'équation de Boltzmann (d'après R. J. DiPerna et P.-L. Lions)", *Séminaire Bourbaki* 1987–1988, Exp. 699, Astérisque 161–162 (1988), 257–281, §2.2, Definition 1 and Proposition 2, pp. 265–266, [Numdam](https://www.numdam.org/item/SB_1987-1988__30__257_0.pdf).
