# Kahane’s martingale Gaussian multiplicative chaos

Kahane’s martingale chaos is the limit of renormalized exponential measures for finite sums of independent Gaussian fields.

Let $d$ be a positive integer, $D$ a bounded nonempty open subset of $\mathbb R^d$, and $\gamma>0$. A kernel $K$ of $\sigma$-positive type is a pointwise sum $K=\sum_{k\ge1}K_k$ of continuous, pointwise nonnegative, positive semidefinite kernels on $D\times D$; the sum can be infinite. Here positive semidefinite means every matrix of values at a finite list of points is positive semidefinite. Choose independent centered Gaussian processes $Y_k$ on a probability space with covariance kernels $K_k$, using jointly measurable versions, and set $X_n=\sum_{k=1}^nY_k$. For Borel $A\subseteq D$ set

$$
M_{n,\gamma}(A)=\int_A \exp\left(\gamma X_n(x)-\frac{\gamma^2}{2}\mathbb E[X_n(x)^2]\right)\,dx.
$$

The martingale Gaussian multiplicative chaos $M_\gamma$ of $K$ with Lebesgue reference measure is the almost-sure Radon measure limit of $M_{n,\gamma}$ against continuous compactly supported test functions on $D$.

## Depends on

- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Nonnegative Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Independence of σ-fields](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Regular measure on a Euclidean domain](../../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md)
- [Real exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/real-exponential-power-series.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Almost-sure martingale convergence](../../../martingales/martingale-convergence-theorems/exists-ae-tendsto-of-pos-part-bdd-2.md)
- [Exponential integral for a normal law](../../../linear-models-multivariate/logistic-negative-log-likelihood-convexity-gradi/measurement-error-in-logistic-regression/integral-exp-affine-gaussian-real.md)
- [Tonelli's theorem](../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md)

## Expansion

Link the finite-sum Gaussian field construction from the positive semidefinite kernels, the nonnegative martingale identity for the mass against each nonnegative continuous compactly supported test function, and the measure-valued assembly of the almost-sure limits on a countable determining class of tests.

## Sources

- R. Rhodes and V. Vargas, *Gaussian multiplicative chaos and applications: a review*, Probab. Surv. 11 (2014), 315–392, [DOI](https://doi.org/10.1214/13-PS218); locators in the [authors’ version](https://arxiv.org/abs/1305.6221v1): Section 1.2 and Section 2.1, (2.1)–(2.2) and the convergence paragraph following (2.2), pp. 6–7, with Lebesgue reference measure.
