# Asymptotic normality of M-estimators under Lipschitz criteria

M-estimators whose criterion is merely Lipschitz in the parameter, such as least absolute deviation or Huber estimators, are still asymptotically normal with sandwich covariance, for consistent near-maximizers under the differentiability, square-integrable envelope and curvature assumptions below.

**Theorem (Lipschitz M-estimators).** Let $X_1, X_2, \dots$ be i.i.d. with law $P$ on a measurable space $\mathcal{X}$, let $\Theta \subseteq \mathbb{R}^k$ be open, and let $x \mapsto m_\theta(x)$ be measurable for each $\theta \in \Theta$. Assume that $\theta \mapsto m_\theta(x)$ is differentiable at $\theta_0$ for $P$-almost every $x$ with derivative $\dot m_{\theta_0}(x)$, and that there is $\dot m \in L^2(P)$ with

$$
|m_{\theta_1}(x) - m_{\theta_2}(x)| \le \dot m(x)\, \|\theta_1 - \theta_2\|
$$

for all $\theta_1, \theta_2$ in a neighbourhood of $\theta_0$. Suppose $\theta \mapsto P m_\theta$ admits the expansion $P m_\theta = P m_{\theta_0} + \tfrac12 (\theta - \theta_0)^\top V_{\theta_0} (\theta - \theta_0) + o(\|\theta - \theta_0\|^2)$ with $V_{\theta_0}$ symmetric and nonsingular. If $\mathbb{P}_n m_{\hat\theta_n} \ge \sup_\theta \mathbb{P}_n m_\theta - o_P(n^{-1})$ and $\hat\theta_n \to \theta_0$ in probability, then

$$
\sqrt{n}(\hat\theta_n - \theta_0) = -V_{\theta_0}^{-1} \frac{1}{\sqrt{n}} \sum_{i=1}^n \dot m_{\theta_0}(X_i) + o_P(1),
$$

and hence $\sqrt{n}(\hat\theta_n - \theta_0) \rightsquigarrow N_k\bigl(0, V_{\theta_0}^{-1} P \dot m_{\theta_0} \dot m_{\theta_0}^\top V_{\theta_0}^{-1}\bigr)$.

## Expansion

The node breaks into: the class of differences $\{m_\theta-m_{\theta_0}\}$ is $P$-Donsker on a small ball about $\theta_0$ (use the Lipschitz bound to bracket the differences with a square-integrable envelope); the stochastic equicontinuity bound $\mathbb{G}_n(\sqrt n(m_{\theta_0+h/\sqrt n}-m_{\theta_0}) - h^\top \dot m_{\theta_0}) \to 0$ uniformly on compacts; the rate theorem giving $\sqrt n$-consistency; and the argmax continuous mapping theorem applied to the local quadratic criterion $h \mapsto h^\top \mathbb{G}_n \dot m_{\theta_0} + \tfrac12 h^\top V_{\theta_0} h$. The normality theorem for estimating equations with differentiable scores is related, but uses its own hypotheses.

## Depends on

- [Asymptotic normality of a consistent root of an estimating equation](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/tendsto-in-distribution-sqrt-mul-sub-of.md)

## Proof depends on

- [Asymptotic normality of a consistent root of an estimating equation](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/tendsto-in-distribution-sqrt-mul-sub-of.md)
- [Rate-of-convergence theorem for M-estimators](rate-of-convergence-theorem-for-m-estimators.md)
- [Argmax continuous mapping theorem](argmax-continuous-mapping-theorem.md)

## Sources

- A. W. van der Vaart, "Asymptotic Statistics", *Cambridge University Press*, 1998, Theorem 5.23, <https://doi.org/10.1017/cbo9780511802256>.
