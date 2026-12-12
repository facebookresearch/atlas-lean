# Kim–Pollard cube-root asymptotics

Estimators that maximize sharp-edged empirical criteria, such as the shorth, the mode estimator or maximum score, converge at rate $n^{1/3}$ to the maximizer of a Gaussian process with quadratic drift, under the consistency, curvature and process hypotheses below.

**Theorem (Kim–Pollard).** Let $X_1, X_2, \dots$ be i.i.d. with law $P$, let $\Theta \subseteq \mathbb{R}^k$, and let $\{g_\theta : \theta \in \Theta\}$ be measurable functions. Let $\hat\theta_n$ satisfy $\mathbb{P}_n g_{\hat\theta_n} \ge \sup_\theta \mathbb{P}_n g_\theta - o_P(n^{-2/3})$ and $\hat\theta_n \to \theta_0$ in probability, where $\theta_0$ is an interior point of $\Theta$ and the unique maximizer of $\theta \mapsto P g_\theta$. Assume: (i) $P g_\theta$ is twice differentiable at $\theta_0$ with negative definite Hessian $-V$; (ii) the classes $\mathcal{G}_R = \{g_\theta - g_{\theta_0} : \|\theta - \theta_0\| \le R\}$ are uniformly manageable for their envelopes $G_R$, with $P G_R^2 = O(R)$ as $R \downarrow 0$ and $P G_R^2 \mathbf{1}\{G_R > \eta/R\} = o(R)$ as $R \downarrow 0$ for each $\eta > 0$; (iii) $P(g_{\theta_1} - g_{\theta_2})^2 = O(\|\theta_1 - \theta_2\|)$ near $\theta_0$; (iv) the limit

$$
H(s, t) = \lim_{\alpha \to \infty} \alpha\, P\bigl(g_{\theta_0 + s/\alpha} - g_{\theta_0}\bigr)\bigl(g_{\theta_0 + t/\alpha} - g_{\theta_0}\bigr)
$$

exists for all $s, t \in \mathbb{R}^k$; and (v) nondegenerate increments: $H(s,s) - 2H(s,t) + H(t,t) > 0$ for all $s \ne t$. Then $n^{1/3}(\hat\theta_n - \theta_0) \rightsquigarrow \operatorname{argmax}_{t \in \mathbb{R}^k} Z(t)$, where $Z$ is the Gaussian process with continuous sample paths, mean $-\tfrac12 t^\top V t$ and covariance kernel $H$; under (v) its maximizer exists and is almost surely unique.

## Expansion

Expansion requires uniform manageability (a uniform entropy condition) and a maximal inequality giving the modulus $\phi_n(\delta) = \sqrt{\delta}$, hence the cube-root rate from the rate theorem with $r_n = n^{1/3}$. One proves weak convergence in $\ell^\infty(K)$, for every compact $K$, of the localized process $t \mapsto n^{2/3}\mathbb{P}_n(g_{\theta_0 + t n^{-1/3}} - g_{\theta_0})$ to $Z$ via finite-dimensional convergence and stochastic equicontinuity. A separate lemma shows that a Gaussian process with continuous paths, nondegenerate increments and $Z(t) \to -\infty$ as $\|t\| \to \infty$ has a unique maximizer almost surely; without (v) uniqueness can fail (for instance $B(|t|) - t^2$ is symmetric in $t$). The argmax continuous mapping theorem then concludes.

## Depends on

- [Argmax continuous mapping theorem](argmax-continuous-mapping-theorem.md)

## Proof depends on

- [Argmax continuous mapping theorem](argmax-continuous-mapping-theorem.md)
- [Rate-of-convergence theorem for M-estimators](rate-of-convergence-theorem-for-m-estimators.md)

## Sources

- J. Kim and D. Pollard, "Cube root asymptotics", *The Annals of Statistics*, 1990, Main Theorem (Section 1) and Theorem 1.1, <https://doi.org/10.1214/aos/1176347498>.
