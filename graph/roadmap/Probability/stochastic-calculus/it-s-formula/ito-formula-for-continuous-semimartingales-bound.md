# Itô's formula for continuous semimartingales with bounded derivatives

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ be a filtered probability space and $X=X_0+M+A$ a continuous semimartingale: $X_0$ is $\mathcal F_0$-measurable, $M$ is a continuous local martingale with $M_0=0$, and $A$ is a continuous adapted process of finite variation on bounded intervals with $A_0=0$. Let $\langle M\rangle$ be the [quadratic variation process](../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md) of $M$. Let $f:\mathbb R\to\mathbb C$ be twice continuously differentiable with $f'$ and $f''$ bounded. Then, almost surely, for all $t\ge0$,

$$f(X_t)=f(X_0)+\int_0^tf'(X_s)\,dM_s+\int_0^tf'(X_s)\,dA_s+\frac12\int_0^tf''(X_s)\,d\langle M\rangle_s,$$

where the first integral is the [stochastic integral against a continuous local martingale](../it-integral/stochastic-integral-against-continuous-local-mar.md), applied to real and imaginary parts, and the last two are pathwise Lebesgue–Stieltjes integrals. For $M=B$ a Brownian motion, $A=0$ and real $f$, this is [Itô's formula](ito-formula.md).

## Depends on

- [Quadratic variation process $\langle M\rangle$ for continuous local martingales](../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Stochastic integral against continuous local martingales (localized)](../it-integral/stochastic-integral-against-continuous-local-mar.md)

## Proof depends on

- [Local martingales and localization](../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Second-order Taylor sums along a continuous path](tendsto-taylor-sum-sub.md): the remainder on uniform partitions with bounded quadratic sums.
- [Stochastic integral against a semimartingale](semimartingales-with-jumps/stochastic-integral-against-a-semimartingale.md): left-point sums against $M$.
- [Left-endpoint sums for the Lebesgue–Stieltjes integral](../../../Analysis/real-functions/integration/riemann-stieltjes-and-gauge-integrals/the-left-endpoint-riemann-stieltjes-integral/left-endpoint-sums-for-the-lebesgue-stieltjes-integral.md): the first-order term in $A$.
- [The bracket as a limit along nested partitions](../../martingales/quadratic-variation-of-continuous-local-martingales/bracket-limit-along-nested-partitions.md)
- [Finite-variation perturbations of quadratic variation](../../martingales/quadratic-variation-of-continuous-local-martingales/finite-variation-perturbations-of-quadratic-variation.md)
- [Convergence in probability via subsequential almost sure convergence](../../convergence-of-measures/convergence-in-probability/convergence-in-probability-iff-subsequen.md)

## Expansion

- Reduce to real $f$ and justify joint localization of $|M|$, $\langle M\rangle$ and the total variation of $A$.
- Account for the filtration hypotheses of the partition results and identify the left-point limit against $M$ with the localized stochastic integral for the given filtration.
- Show that the sums of squared increments of $X$ weighted by $f''(X)$ at left endpoints converge in probability to $\int_0^t f''(X_s)\,d\langle M\rangle_s$.
- Use continuity of both sides to obtain one event of probability one on which the identity holds for every $t\ge 0$.

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), <https://link.springer.com/book/10.1007/978-3-662-06400-9>, Itô's formula for continuous semimartingales (statement and proof).
- A. Eberle, [*Introduction to Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/IntroStoAn1819/IntroStochAnalysis201819.pdf#page=125), University of Bonn lecture notes, 15 April 2019, §6.2, Lemma 6.5 and the proof of Theorem 6.6, pp. 121–123 (pathwise weighted sums and Taylor remainder), and §8.1, Definition 8.2 and (8.8), pp. 161–162 (decomposition of the integral for continuous adapted integrands).
