# Asymptotic normality of the Whittle estimator

Approximating the Gaussian likelihood of a stationary series by a sum over Fourier frequencies of periodogram-to-spectrum ratios gives the Whittle estimator, which has the same asymptotic normal law as maximum likelihood.

**Theorem (Whittle; Hannan).** Let $(X_t)$ be a causal invertible ARMA($p,q$) process driven by i.i.d. noise with mean zero and variance $\sigma^2$, with parameter $\beta = (\phi, \theta)$ in the interior of a compact set of causal invertible parameters without common zeros, and spectral density $\sigma^2 g(\lambda; \beta)/(2\pi)$, $g(\lambda; \beta) = |\theta(e^{-i\lambda})|^2 / |\phi(e^{-i\lambda})|^2$. Let $\hat\beta_n$ minimize

$$
\bar\sigma_n^2(\beta) = \frac{1}{n}\sum_{j} \frac{I_n(\omega_j)}{g(\omega_j; \beta)}
$$

over Fourier frequencies $\omega_j = 2\pi j/n \in (-\pi, \pi]$. Then $\hat\beta_n \to \beta$ almost surely, $\bar\sigma_n^2(\hat\beta_n) \to \sigma^2$, and

$$
\sqrt{n}\,(\hat\beta_n - \beta) \rightsquigarrow N\bigl(0, W(\beta)^{-1}\bigr), \qquad W(\beta) = \frac{1}{4\pi}\int_{-\pi}^{\pi} \nabla_\beta \log g(\lambda; \beta)\, \nabla_\beta \log g(\lambda; \beta)^\top d\lambda,
$$

the same limit as the Gaussian maximum likelihood estimator.

## Expansion

Write $\beta_0$ for the true parameter and $f$ for the corresponding spectral density. The remaining steps are:

- Control the end terms in the circular lag products and prove almost sure convergence of $\bar\sigma_n^2(\beta)$ to $\frac{\sigma^2}{2\pi}\int_{-\pi}^{\pi} g(\lambda;\beta_0)/g(\lambda;\beta)\,d\lambda$ uniformly over the compact parameter set.
- For each directional derivative $h$ of $1/g$ in the parameter at $\beta_0$, prove a central limit theorem for $n^{-1/2}\sum_j h(\omega_j)(I_n(\omega_j)-2\pi f(\omega_j))$ and determine the limiting variance under the stated moment assumptions.
- Establish the limit of the Hessian averaged along the segment from $\beta_0$ to $\hat\beta_n$ and verify that $W(\beta_0)$ is nonsingular.

## Related results

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md) for the first-order autoregressive example.

## Depends on

- [Causality criterion for a stationary ARMA solution](../arma-models-and-autoregressive-inference/causality-criterion-for-arma.md)
- [Invertibility criterion for a stationary ARMA solution](../arma-models-and-autoregressive-inference/invertibility-criterion-for-arma.md) for the polynomial conventions and the causal and invertible parameter domain.
- [Asymptotic distribution of the periodogram](asymptotic-distribution-of-the-periodogram.md) for the definition and normalization of $I_n$.

## Proof depends on

- [Kolmogorov–Szegő formula for the one-step prediction error](kolmogorov-szego-prediction-error-formula.md)
- [Circle mean of the log modulus of a zero-free analytic function](../../../../Analysis/complex-analysis/entire-functions/value-distribution-and-zeros/circle-mean-of-the-log-modulus-without-zeros.md) for the logarithmic normalization of the spectral shape in the identifiability step.
- [Strict Jensen inequality for the moment-generating function](../../../moments/moments-and-moment-generating-functions/exp-mul-integral-lt-mgf.md) at $t=1$ for the log spectral ratio under the uniform frequency law.
- [Boundary maximum of the modulus](../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/boundary-maximum-of-the-modulus.md) for the ratio of the two transfer functions on the unit disc.
- [Maximum modulus principle](../../../../Analysis/complex-analysis/cauchy-theory/maximum-modulus-principle.md) for the equality case at the centre of the disc.
- [Convolution theorem for the discrete Fourier transform](../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/inv-dft-mul-dft.md) for the circular lag products.
- [Separated times and Bernoulli blocks](../../../../Dynamics/ergodic-theory/mixing/correlation-transfer/separated-times-and-bernoulli-blocks.md) for mixing of the two-sided innovation shift.
- [Mixing implies ergodicity](../../../../Dynamics/ergodic-theory/mixing/ergodic.md)
- [Birkhoff pointwise ergodic theorem](../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md) for averages of products at fixed lags.
- [Fejér's theorem](../../../../Analysis/harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md) for uniform approximation of continuous periodic weights by trigonometric polynomials.
- [Uniform convergence of equicontinuous families on compact spaces](../../../../Topology/uniform-spaces/pointwise-and-uniform-convergence-of-equicontinuous-families/equicontinuous-family-converges-uniformly-iff-pointwise.md) for uniformity in the parameter.
- [Parameter derivative of a fixed-interval integral](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md) for derivatives of the log spectral normalization.
- [Fermat's theorem in normed spaces](../../../../Analysis/calculus-in-normed-spaces/fermat-rule/is-local-extr-has-fderiv-at-eq-zero.md) for the score equation at an interior minimum.
- [Hadamard's lemma in integral form](../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-s-theorem-in-several-variables/eq-add-segment-average-fderiv-apply-sub.md) for the Taylor expansion of the vector score.
- [Cramér–Wold device](../../../convergence-of-measures/cramer-wold-theorem/cramer-wold-device.md) for the joint score limit.
- [Slutsky's theorem for a random matrix times a random vector](../../../convergence-of-measures/slutsky-s-theorem-and-the-delta-method/slutsky-s-theorem-for-a-random-matrix-times-a-random-vector.md) for the inverse Hessian and the score.

## Sources

- P. Whittle, "Estimation and information in stationary time series", *Arkiv för Matematik*, 1953, Section 3, <https://doi.org/10.1007/bf02590998> (not read; unverified).
- E. J. Hannan, "The asymptotic theory of linear time-series models", *Journal of Applied Probability*, 1973, Theorems 1 and 2, <https://doi.org/10.1017/s0021900200042145> (not read; unverified).
- P. J. Brockwell and R. A. Davis, "Time Series: Theory and Methods", *Springer*, 1991, Section 10.8, <https://doi.org/10.1007/978-1-4419-0320-4> (not read; unverified).
