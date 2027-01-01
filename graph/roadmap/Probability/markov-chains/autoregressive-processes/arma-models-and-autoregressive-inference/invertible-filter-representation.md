# Invertible filter representation of an ARMA solution

Let $(X_t)_{t\in\mathbb Z}$ be a real weakly stationary solution of a scalar ARMA equation driven by white noise $(Z_t)_{t\in\mathbb Z}$. The solution is **invertible** with respect to this noise if there is a single sequence of real coefficients such that for every $t\in\mathbb Z$,

$$
Z_t=\sum_{j=0}^\infty \pi_j X_{t-j},\qquad \sum_{j=0}^\infty |\pi_j|<\infty.
$$

The random series is interpreted in $L^2$; the index starts at zero, so the current value is allowed.

## Depends on

- [Stationary solution of a scalar ARMA equation](stationary-solution-of-an-arma-equation.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Convergence of a series in order](../../../../Analysis/sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md) for the sum of absolute values.

## Proof depends on

None; this is a definition.

## Sources

- Don Percival, [*Stat 519: Time Series Analysis*, Section VIII](https://faculty.washington.edu/dbp/s519/PDFs/2018/08-overheads-for-printing-2018.pdf), University of Washington, 2018, slide VIII–5, item 3, for the direction of the representation and absolute summability.
- Aditya Guntuboyina, [*Statistics 153 (Time Series): Lecture Five*](https://www.stat.berkeley.edu/~aditya/Site/Statistics_153;_Spring_2012_files/Spring2012Statistics153LectureFive.pdf), UC Berkeley, 31 January 2012, Definition 2.2, p. 2, and §3.1, (1), p. 4, for weak stationarity and white noise.
