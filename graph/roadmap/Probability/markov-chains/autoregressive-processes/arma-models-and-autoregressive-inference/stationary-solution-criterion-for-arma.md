# Existence and uniqueness of a stationary ARMA solution

Fix real white noise $(Z_t)_{t\in\mathbb Z}$ with mean zero and variance $\sigma^2>0$. Distinct times are uncorrelated; independence is not required. For nonnegative integers $p,q$, let

$$
\phi(z)=1-\sum_{k=1}^{p}\phi_kz^k,\qquad \theta(z)=1+\sum_{k=1}^{q}\theta_kz^k
$$

have real coefficients and no common complex zero. Write $B$ for the backward shift, $(BY)_t=Y_{t-1}$. Stationarity means weak stationarity. Equalities and limits of random variables are in $L^2$ at each integer time.

The ARMA equation $\phi(B)X_t=\theta(B)Z_t$ has a stationary solution if and only if $\phi(z)\ne 0$ for every complex $z$ with $|z|=1$. When it exists, the solution is unique for the given noise.

## Expansion

Construct the inverse filter from the Laurent series of $1/\phi$ on an annulus around the unit circle. Link absolute summability, composition on stationary inputs and the coefficient identity that recovers $\theta(B)Z_t$ after applying $\phi(B)$. For uniqueness apply the inverse to any solution.

For necessity compare the filtered spectral measures after centering. Away from zeros of the denominator, justify the spectral density at frequency $\lambda$,

$$
\frac{\sigma^2 |\theta(e^{-i\lambda})|^2}{2\pi |\phi(e^{-i\lambda})|^2}.
$$

Use the absence of common zeros to rule out a zero on the unit circle by local integrability.

## Depends on

- [Stationary solution of a scalar ARMA equation](stationary-solution-of-an-arma-equation.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [A two-sided moving average of white noise is stationary](two-sided-moving-average-of-white-noise.md)
- [Laurent expansion on an annulus](../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/laurent-expansion.md)
- [Cramér spectral representation of stationary processes](../spectral-analysis-of-stationary-series/cramer-spectral-representation-of-stationary-processes.md) for the spectral measure and the action of a filter on a centered stationary process.

## Sources

- Aditya Guntuboyina, [*Statistics 153 (Time Series): Lecture Five*](https://www.stat.berkeley.edu/~aditya/Site/Statistics_153;_Spring_2012_files/Spring2012Statistics153LectureFive.pdf), UC Berkeley, 31 January 2012, Definition 2.2, p. 2, and §3.1, (1), p. 4, for weak stationarity and white noise.
- Aditya Guntuboyina, [*Statistics 153 (Time Series): Lecture Seven*](https://www.stat.berkeley.edu/~aditya/Site/Statistics_153;_Spring_2012_files/Spring2012Statistics153LectureSeven.pdf), UC Berkeley, 7 February 2012, p. 2 for the closed disc and §3, pp. 3–4, for the equation, uniqueness, the unit-circle and causality tests and the causal coefficient series.
- Don Percival, [*Stat 519: Time Series Analysis*, Section VIII](https://faculty.washington.edu/dbp/s519/PDFs/2018/08-overheads-for-printing-2018.pdf), University of Washington, 2018, slides VIII–2 and VIII–4 to VIII–6 for the polynomial convention, the three root tests and the two representations; VIII–12 to VIII–17 for the inverse filters and both coefficient identities.
- P. J. Brockwell and R. A. Davis, [*Time Series: Theory and Methods*](https://doi.org/10.1007/978-1-4419-0320-4), Springer, 1991, Theorems 3.1.1 and 3.1.2 (not read; unverified).
