# Central limit theorem for mixing vector martingale differences

Let $d \ge 1$ be an integer and let $(D_t)_{t\in\mathbb Z}$ be a strictly stationary sequence of random vectors in $\mathbb R^d$: its law is invariant under the left shift. Suppose $\mathbb E\lVert D_0\rVert^2 < \infty$. Write $\mathcal F_t = \sigma(D_s : s \le t)$. Assume the martingale difference condition: for each $t \in \mathbb Z$ and each positive integer $j$,

$$
\mathbb E[D_t \mid \mathcal F_{t-j}] = 0 \quad\text{almost surely}.
$$

Assume also that for any fixed nonnegative integers $k,\ell$ and bounded Borel functions $g:(\mathbb R^d)^{k+1}\to\mathbb R$ and $h:(\mathbb R^d)^{\ell+1}\to\mathbb R$,

$$
\operatorname{Cov}\bigl(g(D_0,\ldots,D_k),h(D_n,\ldots,D_{n+\ell})\bigr) \longrightarrow 0
\qquad (n\to\infty).
$$

Then, with $V$ the covariance matrix of $D_0$,

$$
\frac{1}{\sqrt n}\sum_{t=1}^n D_t \xrightarrow{\mathrm{d}} \mathcal N_d(0,V).
$$

## Depends on

- [The two-sided left shift](../../../../Dynamics/ergodic-theory/mixing/two-sided-shift.md)
- [Conditional expectation given a σ-field](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Covariance matrix of a random vector](../../../moments/variances-and-covariances/covariance-matrices/cov-matrix.md)
- [Multivariate normal distribution](../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)

## Proof depends on

- [Correlation convergence on dense tests implies strong mixing](../../../../Dynamics/ergodic-theory/mixing/correlation-transfer/dense-tests-imply-mixing.md)
- [Mixing implies ergodicity](../../../../Dynamics/ergodic-theory/mixing/ergodic.md)
- [Birkhoff pointwise ergodic theorem (ergodic case)](../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Martingale CLT under the Lindeberg condition](../../../central-limit-theorems/mcleish-s-martingale-central-limit-theorem/tendsto-in-distribution-martingale-linde.md)
- [Variance of a linear combination as a covariance quadratic form](../../../moments/variances-and-covariances/covariance-matrices/dot-product-cov-matrix-mul-vec.md)
- [The covariance matrix is positive semidefinite](../../../moments/variances-and-covariances/covariance-matrices/pos-semidef-covariance-matrix.md)
- [One-dimensional projections of a multivariate Gaussian](../../../central-limit-theorems/multivariate-central-limit-theorem/has-law-inner-multivariate-gaussian.md)
- [Cramér–Wold device](../../../convergence-of-measures/cramer-wold-theorem/cramer-wold-device.md)

## Sources

- Anna Mikusheva (Paul Schrimpf, scribe), [*Limit Theorems, OLS, and HAC*](https://ocw.mit.edu/courses/14-384-time-series-analysis-fall-2013/afe0120e70858724b3d6c44d888aac36_MIT14_384F13_lec2.pdf), MIT OpenCourseWare, 14.384 Time Series Analysis, Lecture 2, revised September 9, 2013, p. 3, Definition 5 and Theorem 6, and p. 4, Remarks 10–11 (vector and martingale difference cases).
