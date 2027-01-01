# Itô processes and their quadratic variation

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ be a filtered probability space and $B$ a real $(\mathcal F_t)$-Brownian motion. Consider an [Itô representation](ito-representation.md)

$$
X_t=X_0+\int_0^t b_s\,ds+\int_0^t\sigma_s\,dB_s,\qquad t\ge0,
$$

where $X_0$ is $\mathcal F_0$-measurable and $b,\sigma$ are progressively measurable with $\int_0^t|b_s|\,ds<\infty$ and $\int_0^t\sigma_s^2\,ds<\infty$ almost surely for every finite $t$. The drift integral is pathwise and the stochastic integral is the [localized Itô integral](../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md). By [regularity of the representation](ito-process-regularity.md), $X$ is adapted and almost surely has continuous paths.

1. **Quadratic variation.** Fix $t\ge0$. For every sequence of deterministic partitions $0=t_{n,0}<\cdots<t_{n,m_n}=t$ of $[0,t]$ whose largest interval length tends to zero,

    $$
    \sum_{k=0}^{m_n-1}\bigl(X_{t_{n,k+1}}-X_{t_{n,k}}\bigr)^2
    \xrightarrow[n\to\infty]{\mathbb P}[X]_t=\int_0^t\sigma_s^2\,ds.
    $$

    The convergence is in probability. At $t=0$ the sum is empty and both sides are zero.

2. **Uniqueness of the decomposition.** Suppose a second representation with the same driver $B$ and the same hypotheses satisfies, almost surely for all $t\ge0$,

    $$
    X_0+\int_0^t b_s\,ds+\int_0^t\sigma_s\,dB_s
    =X'_0+\int_0^t b'_s\,ds+\int_0^t\sigma'_s\,dB_s.
    $$

    Then $X_0=X'_0$ almost surely, and $b=b'$ and $\sigma=\sigma'$ almost everywhere for $ds\otimes d\mathbb P$.

## Depends on

- [An Itô representation driven by a real Brownian motion](ito-representation.md)
- [Localized Itô integral and integrals up to stopping times](../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md): in particular, stopping when the accumulated squared integrand reaches a fixed level.

## Proof depends on

- [Adaptedness and path regularity of an Itô process](ito-process-regularity.md): continuity and finite variation of the drift on compact intervals.
- [Finite-variation perturbations of quadratic variation](../../martingales/quadratic-variation-of-continuous-local-martingales/finite-variation-perturbations-of-quadratic-variation.md): both the drift square and the drift–martingale cross term.
- [Martingale property for progressive integrands](../it-integral/martingale-ito-integral-of-is-progressiv.md): the stochastic integral stopped at a bounded energy level.
- [The compensated square of a Brownian Itô integral](compensated-square-of-ito-integral.md): the square of that stopped integral minus the stopped energy.
- [Preservation of martingales by the usual augmentation](../../martingales/stopping-times-and-martingale-problems/martingales-and-martingale-problems-are-preserve.md): for the two stopped martingales on each finite horizon, without imposing the usual conditions on the original filtration.
- [Quadratic sums converge to the bracket of a continuous local martingale](quadratic-sums-converge-to-the-bracket.md): applied before removing the energy cutoff.
- [A continuous local martingale of finite variation is constant](../../martingales/quadratic-variation-of-continuous-local-martingales/finite-variation-local-martingale-is-constant.md): for the difference of the two stochastic terms, both stopped at the earlier of the two energy cutoffs.
- [Difference isometry](../it-integral/ito-integral-isometry-sub.md): identification of the two stopped diffusion coefficients.
- [An affine indefinite integral forces an almost everywhere constant integrand](../../../MeasureTheory/real-functions/absolutely-continuous-functions/ae-eq-of-integral-eq-affine.md): applied to $b-b'$ with zero primitive on each finite interval.

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, Chapter 3, continuous semimartingales (definition and statement).
- S. P. Lalley, [*Notes on the Itô Calculus*](https://www.stat.uchicago.edu/~lalley/Courses/385/ItoIntegral.pdf), University of Chicago, November 14, 2016, §1.2, property (G), §1.5, Proposition 7, and §2.2, (24)–(27) (compensated square, localization and the expression for $[X]$).
- A. Eberle, [*Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn_19/StochasticAnalysis2019.pdf), University of Bonn, November 1, 2019, the remark following Definition 6.1, p. 102 (uniqueness of the continuous finite-variation and local martingale parts), and §6.3, Corollaries 6.19 and 6.22 and Theorem 6.23 (partition limit, constancy and martingale characterization).
