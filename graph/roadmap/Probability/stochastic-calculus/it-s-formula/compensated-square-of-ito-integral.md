# The compensated square of a Brownian Itô integral

Let $B$ be a real Brownian motion on a filtered probability space $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$, adapted with $B_t-B_s$ independent of $\mathcal F_s$ whenever $s\le t$. Let $H$ be a real progressively measurable process such that $\mathbb E\int_0^T H_u^2\,du<\infty$ for each finite $T\ge0$. Set

$$
I_t=\int_0^t H_u\,dB_u,\qquad C_t=\int_0^t H_u^2\,du.
$$

Then $I^2-C$ is an integrable $(\mathcal F_t)$-martingale. In particular, for $0\le s\le t$,

$$
\mathbb E[I_t^2-C_t\mid\mathcal F_s]=I_s^2-C_s\qquad\text{almost surely}.
$$

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md): progressive measurability and adaptedness.
- [Itô integral process](../it-integral/ito-integral-2.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Adaptedness of the time integral](../ordinary-integrals-of-progressive-processes/adapted-time-integral.md): applied to $H^2$.
- [Itô integral of an elementary integrand](../it-integral/ito-integral.md): the increment formula on a single step.
- [Martingale property of the elementary integral](../it-integral/martingale-ito-integral.md)
- [Density of elementary integrands](../it-integral/is-ito-approximable-of-is-progressive.md): approximation on each finite horizon.
- [Convergence of the elementary integrals in mean square](../it-integral/tendsto-to-l2-ito-integral.md)
- [The Itô integral process represents the mean-square integral](../it-integral/ito-integral-ae-eq.md)

## Sources

- S. P. Lalley, [*Notes on the Itô Calculus*](https://www.stat.uchicago.edu/~lalley/Courses/385/ItoIntegral.pdf), University of Chicago, November 14, 2016, §1.1, Proposition 2, pp. 3–4, and §1.2, property (G), (12), p. 6 (the integrand space is defined by approximation in (7)).
