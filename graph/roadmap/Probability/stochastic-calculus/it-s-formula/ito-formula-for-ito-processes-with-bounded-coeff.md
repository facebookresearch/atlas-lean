# Itô's formula for Itô processes with bounded coefficients

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ be a filtered probability space and $B$ a real $(\mathcal F_t)$-Brownian motion: adapted, with continuous paths, $B_0=0$, and each increment $B_t-B_s$ ($s\le t$) independent of $\mathcal F_s$ with law $\mathcal N(0,t-s)$. Let

$$X_t=X_0+\int_0^tb_s\,ds+\int_0^t\sigma_s\,dB_s$$

be an [Itô process](ito-processes-and-their-quadratic-variation.md) with progressively measurable coefficients bounded by a constant, $|b_s|\le C$ and $|\sigma_s|\le C$, and an $\mathcal F_0$-measurable $X_0$. Let $f:[0,\infty)\times\mathbb R\to\mathbb R$ be $C^{1,2}$ with $f$, $\partial_tf$, $\partial_xf$ and $\partial_{xx}f$ bounded and continuous. Then for every $t\ge0$, almost surely,

$$f(t,X_t)=f(0,X_0)+\int_0^t\Bigl(\partial_tf(s,X_s)+b_s\,\partial_xf(s,X_s)+\frac12\sigma_s^2\,\partial_{xx}f(s,X_s)\Bigr)ds+\int_0^t\sigma_s\,\partial_xf(s,X_s)\,dB_s .$$

For $b=0$, $\sigma=1$ and $X_0=0$ this is [Itô's formula for $f(t,B_t)$](ito-formula-for-f-t-b-t-with-bounded-derivatives.md), and for time-independent $f$ the formula of [Itô's formula](ito-formula.md).

## Depends on

- [Itô processes and their quadratic variation](ito-processes-and-their-quadratic-variation.md)

## Proof depends on

- [Itô's formula for $f(t,B_t)$ with bounded derivatives](ito-formula-for-f-t-b-t-with-bounded-derivatives.md)
- [Left-point sums against an Itô integral](left-point-sums-against-an-ito-integral.md)
- [Weighted quadratic variation of a continuous path](weighted-quadratic-variation-of-a-continuous-path.md)
- [Convergence in probability via subsequential a.s. convergence](../../convergence-of-measures/convergence-in-probability/convergence-in-probability-iff-subsequen.md)
- [Left-point Riemann sums of a continuous function](tendsto-sum-riemann-uniform.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Continuity on a compact uniform space implies uniform continuity](../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)
- [Itô isometry for progressive integrands](../it-integral/lintegral-ito-integral-sq-of-is-progress.md)
- [Martingale property for progressive integrands](../it-integral/martingale-ito-integral-of-is-progressiv.md)

## Expansion

A full proof page must establish the following.

- Telescope over partitions of $[0,t]$, separating the time increment from the second-order expansion in space. Control the total remainder by uniform continuity of $\partial_t f$ and $\partial_{xx}f$ on compact rectangles containing the path.
- For the weighted limit with bounded continuous adapted weights, pass from convergence in probability of the quadratic sums of $M_s=\int_0^s\sigma_r\,dB_r$ at each $s$ to almost sure convergence simultaneously for $0\le s\le t$ along a further subsequence of every subsequence.
- For deterministic $\sigma$ with $b=0$ and $X_0=0$, justify applying the formula to $x^2$ by truncation to recover $\mathbb EX_t^2=\int_0^t\sigma_s^2\,ds$.

## Sources

- A. Eberle, [*Introduction to Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/IntroStoAn1516/IntroStochAnalysis2015.pdf), University of Bonn lecture notes, February 23, 2016, §6.1, Remarks (2)–(3), pp. 187–188 (left-point sums for the drift), §6.2, Lemma 6.3, pp. 193–194 (pathwise weighting), and §8.1, proof of Theorem 8.1(1), p. 250 (square-integrable case of the first-order stochastic limit).
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, Itô's rule for continuous semimartingales (statement and proof).
