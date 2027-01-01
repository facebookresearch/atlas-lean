# Expectation of a simple function on a box partition

For a function that is constant on the boxes of a finite axis-aligned partition, its expectation is a finite sum: each box contributes its value times its probability, and under a product law that probability is a product of increments of one-dimensional distribution functions.

Let $\{\mathcal{T}_m\}_{m=1}^{M}$, $M \ge 1$, be disjoint axis-aligned boxes covering $\mathbb{R}^{D}$, each $\mathcal{T}_m = \prod_{d=1}^{D} (a_{m,d}, b_{m,d}]$ with $-\infty \le a_{m,d} < b_{m,d} \le +\infty$, and let $f$ take the constant value $f_m$ on $\mathcal{T}_m$. Let the random vector $\tilde{\boldsymbol{x}}_k$ have probability law $P_k$ on $\mathbb{R}^{D}$. Then

$$
\mathbb{E}\big[f(\tilde{\boldsymbol{x}}_k)\big] = \sum_{m=1}^{M} f_m \, P_k(\mathcal{T}_m) .
$$

If $P_k$ is a product of coordinate laws, with distribution functions $F_{k,d}$ extended by $F_{k,d}(-\infty) = 0$ and $F_{k,d}(+\infty) = 1$, then

$$
\mathbb{E}\big[f(\tilde{\boldsymbol{x}}_k)\big] = \sum_{m=1}^{M} f_m \prod_{d=1}^{D} \big[ F_{k,d}(b_{m,d}) - F_{k,d}(a_{m,d}) \big] .
$$

For $T \ge 1$ such functions $f_t$, the $t$-th constant on its own finite partition $\{\mathcal{T}_{t,m}\}_{m=1}^{M_t}$ with values $f_{t,m}$, their average $\bar{f} = T^{-1}\sum_{t=1}^{T} f_t$ satisfies

$$
\mathbb{E}\big[\bar{f}(\tilde{\boldsymbol{x}}_k)\big] = \frac{1}{T} \sum_{t=1}^{T} \sum_{m=1}^{M_t} f_{t,m} \prod_{d=1}^{D} \big[ F_{k,d}(b_{t,m,d}) - F_{k,d}(a_{t,m,d}) \big] .
$$

The half-open boxes make the tile of a point unambiguous, and infinite endpoints are needed because a partition of $\mathbb{R}^{D}$ has unbounded tiles, for which no minimum or maximum coordinate exists; atomic coordinate laws are covered by the same displays. Integrability is automatic, since each such function takes finitely many values.

## Depends on

None. The finite partition and coordinate laws are stipulated in the statement.

## Proof depends on

- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Finite additivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md)
- [Law of a random element](../../probability-measures/probability-measure-map.md)
- [Measure of a box in a finite product](measure-pi-pi.md)
- [Independent random variables](independence/i-indep-fun.md)
- [Joint law of a finite independent family of random variables](joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Mass of a half-open interval via the cdf](../../../distributions/distribution-functions/cumulative-distribution-function/measure-ioc-eq-of-real-cdf.md)
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)

## Context

Graduate. The computational core of Golem by Aldeghi, Häse, Hickman, Tamblyn and Aspuru-Guzik: it turns an intractable integral into a closed-form sum, so robustness can be estimated at every candidate during a sequential laboratory campaign. No theory of regression trees is needed for a given finite partition. When these functions are used as surrogates for an objective, the identities are exact for the surrogates; the error relative to the objective is the fitting error, not an integration error.

## Sources

- Matteo Aldeghi, Florian Häse, Riley J. Hickman, Isaac Tamblyn and Alán Aspuru-Guzik, *Golem: an algorithm for robust experiment and process optimization*, Chemical Science 12 (2021) 14792–14807, supplementary Section S.1 A: Eqs. 13–16 for the finite tile sum, which this page states for any probability law on $\mathbb{R}^{D}$; Eqs. 17–19 for the coordinate factorization, which needs a product law and which this page states with endpoints extended by $0$ and $1$; and Eq. 20 for the mean over an ensemble. DOI [10.1039/d1sc01545a](https://doi.org/10.1039/d1sc01545a), arXiv:[2103.03716v2](https://arxiv.org/abs/2103.03716v2).
