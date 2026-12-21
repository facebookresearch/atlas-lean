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

The node needs: the concentrated local Whittle objective $R(d)$ obtained by profiling out $G$; consistency via uniform convergence of $R(d) - R(d_0)$ using approximations of $I_n(\lambda_j)/f(\lambda_j)$ by i.i.d.-like ratios for the low frequencies $j \le m$ (Robinson's bounds on $\mathbb{E}[I_n(\lambda_j)/f(\lambda_j)]$ and their covariances); a central limit theorem for the score $m^{-1/2}\sum_{j \le m}\nu_j(I_n(\lambda_j)/(G\lambda_j^{-2d_0}) - 1)$ with $\nu_j = \log j - m^{-1}\sum\log k$, proved by martingale approximation of the weighted periodogram; and the second-derivative limit $4$, giving variance $1/4$.

## Depends on

- [Asymptotic normality of the Whittle estimator](whittle-estimation-for-causal-invertible-arma-processes.md)

## Proof depends on

- [Asymptotic normality of the Whittle estimator](whittle-estimation-for-causal-invertible-arma-processes.md)
- [Martingale CLT under the conditional-variance normalization](../../../central-limit-theorems/martingale-clt-under-the-conditional-variance-no/tendsto-in-distribution-martingale-cond.md)

## Sources

- P. M. Robinson, "Gaussian semiparametric estimation of long range dependence", *The Annals of Statistics*, 1995, Theorems 1 and 2, <https://doi.org/10.1214/aos/1176324317>.
