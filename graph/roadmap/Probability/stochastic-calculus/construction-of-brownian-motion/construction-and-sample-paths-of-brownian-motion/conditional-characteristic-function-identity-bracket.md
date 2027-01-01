# Conditional characteristic function of increments under the identity bracket condition

Let $d\ge1$ and let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ be a filtered probability space
with right-continuous filtration and all null sets in $\mathcal F_0$. Suppose $M=(M^1,\ldots,M^d)$ starts
at zero and its coordinates are continuous $(\mathcal F_t)$-local martingales. Assume that almost surely,
for all $t\ge0$, each coordinate has quadratic variation $t$ and distinct coordinates have zero quadratic
covariation.

For each $0\le s<t$ and each $u\in\mathbb R^d$, almost surely,

$$
\mathbb E\left[\exp\bigl(i u\cdot(M_t-M_s)\bigr)\mid\mathcal F_s\right]
=\exp\left(-\tfrac12(t-s)\|u\|^2\right).
$$

Here $i^2=-1$, the dot and norm are Euclidean, and conditional expectation is taken separately on the
real and imaginary parts. The vector $M_t-M_s$ is independent of $\mathcal F_s$ and has distribution
$\mathcal N(0,(t-s)I_d)$, where $I_d$ is the identity matrix.

## Depends on

- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation and covariation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Conditional expectation given a σ-field](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Characteristic function of a measure](../../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Multivariate normal distribution](../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)

## Proof depends on

- [Fourier martingales for a continuous local martingale with identity bracket matrix](fourier-martingales-for-identity-bracket.md)
- [Taking out what is known](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md), applied to real and imaginary parts.
- [Integrals of conditional expectations over conditioning events](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Characteristic function of a Gaussian vector](../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/char-fun-eq-of-is-gaussian.md)
- [Characteristic functions determine finite measures](../../../characteristic-functions/characteristic-functions-of-finite-measures/inversion-formula/char-fun-determines-finite-measures.md), for the measures $B\mapsto\mathbb P(A\cap\{M_t-M_s\in B\})$ on Borel sets $B\subseteq\mathbb R^d$, one for each $A\in\mathcal F_s$.

## Sources

- D. Chua, [*Part III — Stochastic Calculus and Applications*](https://dec41.user.srcf.net/notes/III_L/stochastic_calculus_and_applications.pdf), notes on R. Bauerschmidt's lectures, Lent 2018, §2.2, p. 11 (usual conditions), and §3.6, pp. 35–36, the claim about the conditional characteristic function and the identification of the increment in the proof of Lévy's characterization.
