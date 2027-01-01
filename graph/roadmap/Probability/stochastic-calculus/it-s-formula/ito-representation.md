# An Itô representation driven by a real Brownian motion

On a filtered probability space $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$, let $B$ be a real Brownian motion for this filtration. Thus $B$ is adapted, starts at zero, has continuous paths, and for $0\le s<t$ the increment $B_t-B_s$ is independent of $\mathcal F_s$ with law $\mathcal N(0,t-s)$.

An **Itô representation** with driver $B$ consists of a real $\mathcal F_0$-measurable random variable $\xi$ and real progressively measurable processes $b,\sigma$ such that for every finite $T\ge0$, almost surely,

$$
\int_0^T |b_s|\,ds<\infty,\qquad \int_0^T \sigma_s^2\,ds<\infty.
$$

The process represented by these data is

$$
X_t=\xi+A_t+M_t,\qquad
A_t=\int_0^t b_s\,ds,\qquad M_t=\int_0^t\sigma_s\,dB_s,\qquad t\ge0.
$$

Here $A_t$ is the pathwise Lebesgue integral, [taken to be zero](../ordinary-integrals-of-progressive-processes/adapted-time-integral.md) when the path is not integrable on $(0,t]$. For $M$ take an adapted version with almost surely continuous paths of the localized Itô integral. A real process of this form is called an **Itô process**.

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md): adaptedness and progressive measurability.
- [Localized Itô integral and integrals up to stopping times](../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md): the integral defining $M$.

## Proof depends on

This is a definition.

## Sources

- S. P. Lalley, [*Notes on the Itô Calculus*](https://www.stat.uchicago.edu/~lalley/Courses/385/ItoIntegral.pdf), University of Chicago, November 14, 2016, §1.5, (17)–(18) and Proposition 7, and §2.2, (24)–(26), pp. 12–13 (one driving coordinate, on each finite horizon).
- Mathlib, `intervalIntegral.integral_undef`, `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic`, at the pinned revision (the convention on nonintegrable paths).
