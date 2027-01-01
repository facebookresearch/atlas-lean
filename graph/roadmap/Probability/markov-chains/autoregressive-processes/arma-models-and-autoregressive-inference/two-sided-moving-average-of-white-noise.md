# A two-sided moving average of white noise is stationary

On a probability space, let $(Z_t)_{t\in\mathbb Z}$ be real white noise: the variables are centered, have the same finite variance $\sigma^2>0$, and are uncorrelated at distinct times. Let $(w_j)_{j\in\mathbb Z}$ be real coefficients with $\sum_{j\in\mathbb Z}|w_j|<\infty$. The two-sided moving average

$$
Y_t=\sum_{j\in\mathbb Z}w_jZ_{t-j},\qquad t\in\mathbb Z,
$$

exists in $L^2$ and is weakly stationary. Stationarity here means finite second moments, a constant mean and covariance depending only on the time lag.

## Depends on

- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) for the first and second moments.

## Proof depends on

- [$L^p$ is complete for $1 \le p \le \infty$](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)
- [Absolute summability in a complete seminormed group](../../../../Analysis/sequences-and-series/convergence/convergence-tests/summable-norms-imply-summability/absolute-summability-in-a-complete-seminormed-gr.md)
- [Continuity of the second moment pairing in $L^2$](../../../distributions/continuous/gaussian-and-log-normal-laws/closure-of-gaussian-laws-under-l-limits/tendsto-integral-mul-of-tendsto-e-lp-nor.md)

## Sources

- Aditya Guntuboyina, [*Statistics 153 (Time Series): Lecture Five*](https://www.stat.berkeley.edu/~aditya/Site/Statistics_153;_Spring_2012_files/Spring2012Statistics153LectureFive.pdf), UC Berkeley, 31 January 2012, Definition 2.2, p. 2, and §3.1, (1), p. 4, for weak stationarity and white noise.
- Aditya Guntuboyina, [*Statistics 153 (Time Series): Lecture Six*](https://www.stat.berkeley.edu/~aditya/Site/Statistics_153;_Spring_2012_files/Spring2012Statistics153LectureSix.pdf), UC Berkeley, 2 February 2012, §2, pp. 1–2, in particular the two-sided series on p. 2, for existence and stationarity under absolute summability.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Summable.of_norm_bounded`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/InfiniteSum.lean#L111) for convergence in a complete space, applied to the $L^2$ series.
