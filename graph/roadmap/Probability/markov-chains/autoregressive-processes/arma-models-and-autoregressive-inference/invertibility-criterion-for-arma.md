# Invertibility criterion for a stationary ARMA solution

Fix real white noise $(Z_t)_{t\in\mathbb Z}$ with mean zero and variance $\sigma^2>0$. Distinct times are uncorrelated; independence is not required. For nonnegative integers $p,q$, let

$$
\phi(z)=1-\sum_{k=1}^{p}\phi_kz^k,\qquad \theta(z)=1+\sum_{k=1}^{q}\theta_kz^k
$$

have real coefficients and no common complex zero. Write $B$ for the backward shift, $(BY)_t=Y_{t-1}$. Stationarity means weak stationarity. Equalities and limits of random variables are in $L^2$ at each integer time.

Let $X$ be a stationary solution of $\phi(B)X_t=\theta(B)Z_t$ for this fixed noise. It is invertible if and only if $\theta(z)\ne 0$ for all complex $z$ with $|z|\le 1$. Here invertibility means that a single sequence of real coefficients gives

$$
Z_t=\sum_{j=0}^{\infty}\pi_j X_{t-j},\qquad \sum_{j=0}^{\infty}|\pi_j|<\infty.
$$

In that case the coefficients satisfy

$$
\sum_{j=0}^{\infty}\pi_jz^j=\frac{\phi(z)}{\theta(z)},\qquad |z|\le 1.
$$

## Expansion

When $\theta$ has no zero on the closed disc, link the absolutely summable Taylor coefficients of $\phi/\theta$ and justify composing the one-sided inverse with the stationary solution, which need not be causal. Conversely, apply $\phi(B)$ to the proposed recovery of $Z$ and use the equation to compare coefficients on the white noise. Extend the resulting analytic identity to the boundary and exclude a common zero.

## Depends on

- [Stationary solution of a scalar ARMA equation](stationary-solution-of-an-arma-equation.md)
- [Invertible filter representation of an ARMA solution](invertible-filter-representation.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Existence and uniqueness of a stationary ARMA solution](stationary-solution-criterion-for-arma.md)
- [Laurent expansion on an annulus](../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/laurent-expansion.md)

## Sources

- Aditya Guntuboyina, [*Statistics 153 (Time Series): Lecture Five*](https://www.stat.berkeley.edu/~aditya/Site/Statistics_153;_Spring_2012_files/Spring2012Statistics153LectureFive.pdf), UC Berkeley, 31 January 2012, Definition 2.2, p. 2, and §3.1, (1), p. 4, for weak stationarity and white noise.
- Don Percival, [*Stat 519: Time Series Analysis*, Section VIII](https://faculty.washington.edu/dbp/s519/PDFs/2018/08-overheads-for-printing-2018.pdf), University of Washington, 2018, slides VIII–2 and VIII–4 to VIII–6 for the polynomial convention, the three root tests and the two representations; VIII–12 to VIII–17 for the inverse filters and both coefficient identities.
- P. J. Brockwell and R. A. Davis, [*Time Series: Theory and Methods*](https://doi.org/10.1007/978-1-4419-0320-4), Springer, 1991, Theorems 3.1.1 and 3.1.2 (not read; unverified).
