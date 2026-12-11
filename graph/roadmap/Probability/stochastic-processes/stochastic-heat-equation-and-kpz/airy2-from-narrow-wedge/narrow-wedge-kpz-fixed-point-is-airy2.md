# The KPZ fixed point from narrow-wedge data is the Airy$_2$ process

For $\mathfrak h_0\in\mathrm{UC}$, the space of [upper semicontinuous height profiles](../uc.md), let $\mathfrak h(t,\cdot\,;\mathfrak h_0)$ be the [KPZ fixed point](../kpz-fixed-point.md) started from $\mathfrak h_0$. For $u\in\mathbb R$, the **narrow wedge** at $u$ is the profile $\mathfrak d_u\in\mathrm{UC}$ with $\mathfrak d_u(u)=0$ and $\mathfrak d_u(x)=-\infty$ for $x\ne u$.

For every $u\in\mathbb R$, the process $x\mapsto\mathfrak h(1,x;\mathfrak d_u)+(x-u)^2$ has the finite-dimensional distributions of the [Airy$_2$ process](airy2-process.md) $\mathcal A_2$: for every $m\ge1$, all $x_1<\dots<x_m$ and all $a_1,\dots,a_m\in\mathbb R$,

$$
\mathbb P\bigl(\mathfrak h(1,x_i;\mathfrak d_u)+(x_i-u)^2\le a_i,\ i=1,\dots,m\bigr)=\mathbb P\bigl(\mathcal A_2(x_i)\le a_i,\ i=1,\dots,m\bigr).
$$

**Conventions.** The time is $t=1$ in the normalization of the KPZ fixed point page. The parabola is centred at the wedge's position $u$, while the Airy$_2$ process on the right is not shifted.

## Depends on

- [UC](../uc.md)
- [KPZ fixed point](../kpz-fixed-point.md)
- [The Airy$_2$ process](airy2-process.md)

## Proof depends on

- [KPZ fixed point](../kpz-fixed-point.md)
- [The Airy$_2$ process](airy2-process.md)

## Expansion

Break this down into three steps:

1. the Brownian hitting operator of the Matetski–Quastel–Remenik formula for narrow-wedge initial data, which is explicit: MQR obtain the Airy processes "by starting with special initial data for which the hitting times are explicit" (§4.4, p. 160);
2. the identification, at $t=1$, of the kernel in the Fredholm determinant formula of the KPZ fixed point with the extended Airy kernel of the Airy$_2$ process, after the shift by $(x_i-u)^2$ and a conjugation;
3. the invariance of the Fredholm determinant under that conjugation.

MQR carry out these steps for half-flat initial data on p. 161, using (3.12) and the reflection principle, and say that the Airy$_1$ and Airy$_2$ processes "can be obtained analogously".

## Sources

- K. Matetski, J. Quastel and D. Remenik, *The KPZ fixed point*, Acta Math. 227 (2021), 115–203, <https://doi.org/10.4310/ACTA.2021.v227.n1.a3>; read in the published version ([public-access copy](https://par.nsf.gov/servlets/purl/10332314)): §4.4, (4.14), p. 160, an identity in distribution of processes in $x$. The half-flat case on p. 161 ends in the corresponding identity of $m$-point distributions. The formula of Definition 3.12 is (3.30), p. 149, and (4.7) in §4, p. 152.
