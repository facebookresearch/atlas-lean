# Robinson's local Whittle estimator of long memory

The memory parameter of a long-memory series can be estimated semiparametrically from the lowest periodogram ordinates alone, and the local Whittle estimator is asymptotically normal with variance $1/(4m)$ without Gaussianity.

**Theorem (Robinson).** Let $X_t = \mu + \sum_{j \ge 0} \alpha_j \varepsilon_{t-j}$, $\sum_j \alpha_j^2 < \infty$, with $(\varepsilon_t)$ martingale differences having constant conditional variance and bounded fourth moments, and suppose the spectral density satisfies $f(\lambda) = G\lambda^{-2d_0}(1 + O(\lambda^\beta))$ as $\lambda \downarrow 0$, with $G > 0$, $d_0 \in (-\tfrac12, \tfrac12)$ and $\beta \in (0, 2]$, together with the smoothness condition $|d\alpha(\lambda)/d\lambda| = O(|\alpha(\lambda)|/\lambda)$ for $\alpha(\lambda) = \sum_j \alpha_j e^{ij\lambda}$. For $m = m_n$ with

$$
\frac{1}{m} + \frac{m^{1 + 2\beta}(\log m)^2}{n^{2\beta}} \to 0,
$$

let $\hat d$ minimize $R(d) = \log\bigl(\frac{1}{m}\sum_{j=1}^m \lambda_j^{2d} I_n(\lambda_j)\bigr) - \frac{2d}{m}\sum_{j=1}^m \log\lambda_j$ over a closed interval of $(-\tfrac12, \tfrac12)$ containing $d_0$ in its interior, where $\lambda_j = 2\pi j/n$. Then

$$
\sqrt{m}\,(\hat d - d_0) \rightsquigarrow N\bigl(0, \tfrac14\bigr).
$$

## Expansion

The missing results are:

- the profile identity for $R(d)$ with unknown scale $G$ and positivity of the sum inside the logarithm with probability tending to one;
- bounds on the means and covariances of $I_n(\lambda_j)/f(\lambda_j)$ for $1 \le j \le m$;
- separation of $R(d)$ from $R(d_0)$ outside each neighbourhood of $d_0$ with probability tending to one, and consistency of $\hat d$ in probability;
- a central limit theorem for the score $\sqrt m\,R'(d_0)$ with centred log-frequency weights $\nu_j = \log j - m^{-1}\sum_{k=1}^m \log k$;
- convergence in probability of $R''$ to $4$ uniformly between $d_0$ and $\hat d$.

## Depends on

- [Asymptotic normality of the Whittle estimator](whittle-estimation-for-causal-invertible-arma-processes.md)
- [Gaussian (normal) distribution on the real line](../../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)

## Proof depends on

- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)
- [$\log n!$ is $n \log n - n + o(n)$](../../../../Analysis/asymptotic-analysis/asymptotic-expansions-of-series-and-integrals/asymptotic-expansions-of-power-sums/tendsto-log-factorial-div-sub-log.md)
- [An identified maximum is well separated](../../../statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/consistency-of-maximum-likelihood/exists-pos-add-le-of-is-identified-on.md)
- [One step of Wald's consistency argument](../../../statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/consistency-of-maximum-likelihood/dist-lt-of-forall-abs-sub-lt.md)
- [Martingale CLT under the conditional-variance normalization](../../../central-limit-theorems/martingale-clt-under-the-conditional-variance-no/tendsto-in-distribution-martingale-cond.md)
- [Fermat's theorem at a local minimum](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-s-theorem-at-a-local-minimum.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Slutsky's theorem (ratio form)](../../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/div-of-tendsto-in-measure-const.md)
- [Continuous mapping theorem for weak convergence of probability measures](../../../convergence-of-measures/continuous-mapping-theorem/tendsto-map-of-tendsto-of-ae-continuous.md)
- [Scaling a real Gaussian law](scaling-a-real-gaussian-law.md)

## Sources

- P. M. Robinson, "Gaussian semiparametric estimation of long range dependence", *The Annals of Statistics*, 1995, Theorems 1 and 2, <https://doi.org/10.1214/aos/1176324317>.
