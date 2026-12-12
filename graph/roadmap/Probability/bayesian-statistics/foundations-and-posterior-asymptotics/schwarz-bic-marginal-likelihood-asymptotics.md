# Schwarz's theorem: Laplace asymptotics of the marginal likelihood

For regular parametric models the log marginal likelihood equals the maximized log-likelihood minus half the dimension times log n, up to a bounded term, which justifies selecting models by the Bayesian information criterion.

**Theorem (Schwarz; Haughton).** Let $X_1,\dots,X_n$ be i.i.d. from $P_{\theta_0}$ in a $d$-dimensional regular exponential family (more generally, a curved exponential family or a model with a positive definite Fisher information and uniform Laplace expansion), with $\theta_0$ an interior point. Let the prior have a density continuous and positive in a neighbourhood of $\theta_0$, and let $\ell_n(\theta)=\sum_{i\le n}\log p_\theta(X_i)$. Then

$$
\log\int\exp\bigl(\ell_n(\theta)\bigr)\,\Pi(d\theta)=\sup_{\theta}\ell_n(\theta)-\frac d2\log n+O_P(1).
$$

Consequently, for finitely many nested regular models containing the truth, the model maximizing $\mathrm{BIC}=\sup_\theta\ell_n(\theta)-\frac{d}{2}\log n$ is, with probability tending to one, the smallest model containing $P_{\theta_0}$.

The $O_P(1)$ term equals $\log\pi(\hat\theta_n)+\frac d2\log(2\pi)-\frac12\log\det I(\theta_0)+o_P(1)$, so BIC is the leading part of a Laplace approximation of the evidence.

## Expansion

Prove a Laplace approximation lemma: for $\ell_n$ with a unique interior maximizer and Hessian $-nI(\theta_0)(1+o_P(1))$, the integral equals $e^{\ell_n(\hat\theta_n)}(2\pi/n)^{d/2}\det I(\theta_0)^{-1/2}\pi(\hat\theta_n)(1+o_P(1))$, with tails controlled by identifiability. Apply it model by model. For selection consistency, compare BIC across nested models: underfitting costs order $n$ in log-likelihood, overfitting gains only $O_P(1)$ against the penalty difference of order $\log n$.

## Depends on

- [Bayesian information criterion](../../statistical-estimation/likelihood-and-maximum-likelihood-estimators/bic.md)

## Proof depends on

- [Bayesian information criterion](../../statistical-estimation/likelihood-and-maximum-likelihood-estimators/bic.md)

## Sources

- G. Schwarz, *Estimating the dimension of a model*, Annals of Statistics 6(2) (1978), 461–464, <https://doi.org/10.1214/aos/1176344136>.
- D. M. A. Haughton, *On the choice of a model to fit data from an exponential family*, Annals of Statistics 16(1) (1988), 342–355, <https://doi.org/10.1214/aos/1176350709>.
