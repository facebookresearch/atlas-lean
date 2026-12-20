# Mann–Wald asymptotics of least squares in stochastic difference equations

Least squares estimators of the coefficients of a stable autoregression are consistent and asymptotically normal with covariance $\sigma^2\Gamma_p^{-1}$ whatever the noise distribution, as long as the noise is i.i.d. with finite fourth moment.

**Theorem (Mann–Wald).** Let $X_t = \phi_1 X_{t-1} + \dots + \phi_p X_{t-p} + Z_t$ for $t \ge 1$, with fixed initial values $X_0, \dots, X_{1-p}$, i.i.d. noise $(Z_t)$ with mean zero, variance $\sigma^2 > 0$ and $\mathbb{E}Z_t^4 < \infty$, and all zeros of $\phi(z) = 1 - \sum_j \phi_j z^j$ outside the closed unit disc. Let $\hat\phi_n$ minimize $\sum_{t=1}^n (X_t - \sum_j b_j X_{t-j})^2$ over $b \in \mathbb{R}^p$. Then $\hat\phi_n \to \phi$ almost surely and

$$
\sqrt{n}\,(\hat\phi_n - \phi) \rightsquigarrow N_p\bigl(0, \sigma^2 \Gamma_p^{-1}\bigr),
$$

where $\Gamma_p$ is the autocovariance matrix of the stationary solution; moreover $n^{-1}\sum_t (X_t - \hat\phi_n^\top \mathbf{X}_{t-1})^2 \to \sigma^2$ almost surely.

Here $p \ge 1$ is a fixed integer, $n \ge 1$ is the sample size, the observations and innovations are real, and $\phi = (\phi_1, \ldots, \phi_p)^\top \in \mathbb R^p$. The sums over $j$ and $t$ run from $1$ to $p$ and from $1$ to $n$, respectively. Write $\mathbf X_{t-1} = (X_{t-1}, \ldots, X_{t-p})^\top$ and take any measurable choice of minimizer when there are ties.

For the stationary solution $(Y_t)_{t \in \mathbb Z}$ with the same coefficients and innovation law, $\Gamma_p = [\operatorname{Cov}(Y_{-i},Y_{-j})]_{i,j=1}^p$. The arrow $\rightsquigarrow$ denotes convergence in distribution and $N_p(0,V)$ the centred normal law on $\mathbb R^p$ with covariance matrix $V$.

## Depends on

- [Independent random variables](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md): innovations
- [Stationary solution of a scalar ARMA equation](stationary-solution-of-an-arma-equation.md): stationary reference solution
- [Multivariate normal distribution](../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md): limiting law

## Proof depends on

- [Existence and uniqueness of a stationary ARMA solution](stationary-solution-criterion-for-arma.md)
- [Causality criterion for a stationary ARMA solution](causality-criterion-for-arma.md): summable impulse response
- [Bernoulli shifts are ergodic](../../../../Dynamics/ergodic-theory/mixing/ergodic-shift.md): one-sided innovation sequence
- [Birkhoff pointwise ergodic theorem](../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md): finite-window products and innovation squares
- [Young’s inequality with one $\ell^1$ factor](../../../../Analysis/banach-spaces/sequence-spaces/convolution-on-p/norm-l1-conv-le.md): filter tails and fixed initial values
- [Cauchy–Schwarz inequality](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): almost sure lag Gram and score limits
- [Multivariate Yule–Walker equations and block-Toeplitz positive definiteness](../../../../InformationTheory/signal-processing/multivariate-connectivity-and-spectral-granger/multivariate-yule-walker-equations.md): positive definiteness of $\Gamma_p$ for a scalar process
- [Independence of disjoint blocks](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-bi-sup-of-pairwise-disjoint.md): innovation and past
- [Conditional expectation of an independent function](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-of-an-independent-variable.md): conditional innovation moments through order four
- [Taking out what is known](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md): predictable lag weights
- [Martingales](../../../martingales/martingales-submartingales-and-supermartingales/martingale.md): score sums in the natural filtration
- [Martingale CLT under the conditional-variance normalization](../../../central-limit-theorems/martingale-clt-under-the-conditional-variance-no/tendsto-in-distribution-martingale-cond.md): projected scores and conditional Lindeberg condition
- [Cramér–Wold device](../../../convergence-of-measures/cramer-wold-theorem/cramer-wold-device.md): joint score limit
- [Least squares and the normal equations](../../../../ComputerScience/machine-learning/supervised-learning/least-squares-ridge-and-lasso-regression/rss-le-iff-normal.md): coefficient error and residual sum of squares
- [Measurability of the inverse in a complete normed ring](../../../statistical-estimation/likelihood-fisher-information-and-efficiency/fisher-information-and-the-cram-r-rao-bound/likelihood-inference-with-a-vector-parameter/measurable-ring-inverse.md): inverse extended by zero on singular matrices
- [Regularity of operator inversion at an isomorphism](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/regularity-of-operator-inversion.md): inverse Gram limit
- [Slutsky’s theorem for a random matrix times a random vector](../../../convergence-of-measures/slutsky-s-theorem-and-the-delta-method/slutsky-s-theorem-for-a-random-matrix-times-a-random-vector.md): normalized coefficient error
- [Linear images of multivariate Gaussians](../../../distributions/continuous/gaussian-and-log-normal-laws/gaussian-conditioning/map-to-euclidean-lin-multivariate-gaussi.md): Gaussian projections and limiting covariance
- [Convergence in distribution through bounded continuous functions](../../../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md): choice of minimizer on singular samples

## Sources

- H. B. Mann and A. Wald, "On the statistical treatment of linear stochastic difference equations", *Econometrica*, 1943, Theorems 1 and 2, <https://doi.org/10.2307/1905674>.
