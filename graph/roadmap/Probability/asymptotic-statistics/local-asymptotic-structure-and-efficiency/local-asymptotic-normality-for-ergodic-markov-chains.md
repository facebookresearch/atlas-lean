# Local asymptotic normality for ergodic Markov chains

For an ergodic Markov chain whose transition densities are differentiable in quadratic mean, the likelihood of the first $n$ transitions is locally asymptotically normal at rate $\sqrt{n}$, so classical efficiency theory applies to dependent data.

**Theorem (Roussas).** Let $(X_t)_{t \ge 0}$ be a Markov chain on a measurable space $(\mathcal{X}, \mathcal{A})$ with transition densities $p_\vartheta(x, y)$ with respect to a $\sigma$-finite measure $\mu$, $\vartheta$ in an open set $\Theta \subseteq \mathbb{R}^k$. Fix $\theta \in \Theta$ and assume that under $P_\theta$ the chain is stationary and ergodic with stationary law $\pi_\theta$, and that $\vartheta \mapsto p_\vartheta^{1/2}$ is differentiable in quadratic mean at $\theta$ with respect to $\pi_\theta(dx)\mu(dy)$: for some measurable $\dot\ell_\theta$,

$$
\iint \Bigl( p_{\theta+h}^{1/2}(x,y) - p_\theta^{1/2}(x,y) - \tfrac12 h^\top \dot\ell_\theta(x,y)\, p_\theta^{1/2}(x,y) \Bigr)^2 \mu(dy)\, \pi_\theta(dx) = o(\|h\|^2),
$$

with $I_\theta = \mathbb{E}_\theta[\dot\ell_\theta(X_0, X_1)\dot\ell_\theta(X_0, X_1)^\top]$ nonsingular, and assume transition absolute continuity: for $\vartheta$ in a neighbourhood of $\theta$, $p_\vartheta(x, y) = 0$ whenever $p_\theta(x, y) = 0$, for $\pi_\theta \otimes \mu$-almost every $(x, y)$. Then for every $h \in \mathbb{R}^k$, with $\Delta_n = n^{-1/2} \sum_{t=1}^n \dot\ell_\theta(X_{t-1}, X_t)$, the transition log-likelihood ratio satisfies

$$
\Lambda_n(h) = \sum_{t=1}^n \log \frac{p_{\theta + h/\sqrt{n}}(X_{t-1}, X_t)}{p_\theta(X_{t-1}, X_t)} = h^\top \Delta_n - \tfrac12 h^\top I_\theta h + o_{P_\theta}(1), \qquad \Delta_n \rightsquigarrow N_k(0, I_\theta).
$$

$\Lambda_n(h)$ is the log-likelihood ratio of $(X_0, \dots, X_n)$ itself, so the experiments are locally asymptotically normal, whenever the law of $X_0$ does not depend on $\vartheta$; if instead $X_0 \sim \pi_\vartheta$, the full log-likelihood ratio equals $\Lambda_n(h) + o_{P_\theta}(1)$, so local asymptotic normality still holds, provided $\pi_{\theta + h/\sqrt n} \ll \pi_\theta$ and $\|\pi_{\theta + h/\sqrt n} - \pi_\theta\|_{\mathrm{TV}} \to 0$, since then $\log(d\pi_{\theta+h/\sqrt n}/d\pi_\theta)(X_0) \to 0$ in $P_\theta$-probability.

## Expansion

The proof decomposes into: the score increments $\dot\ell_\theta(X_{t-1}, X_t)$ form a stationary ergodic square-integrable martingale difference sequence (conditional mean zero given $X_{t-1}$ by quadratic-mean differentiability); the Lindeberg martingale central limit theorem, whose conditional variance and conditional Lindeberg conditions follow from the ergodic theorem applied to $\dot\ell\dot\ell^\top$ and to $\|\dot\ell\|^2\mathbf{1}\{\|\dot\ell\| > \varepsilon\sqrt n\}$; and a second-order expansion of $\log(1+x)$ applied to square-root likelihood ratios, with the ergodic theorem replacing the law of large numbers, exactly as in the i.i.d. argument that quadratic-mean differentiability implies LAN. Under transition absolute continuity the product of the transition density ratios gives the path likelihood ratio for a common initial law. With varying stationary starts, multiply that product by $(d\pi_{\theta+h/\sqrt n}/d\pi_\theta)(X_0)$ under the initial absolute continuity assumption above. The logarithm of this factor is negligible under the stated total variation convergence. Without transition absolute continuity, quadratic-mean differentiability still allows new transition outcomes of probability $O(\|h\|^4)$ that are null under $\theta$.

## Depends on

- [Quadratic mean differentiability implies local asymptotic normality](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/qmd-lan-and-le-cam-lemmas/qmd-implies-local-asymptotic-normality.md)

## Proof depends on

- [Quadratic mean differentiability implies local asymptotic normality](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/qmd-lan-and-le-cam-lemmas/qmd-implies-local-asymptotic-normality.md)
- [Martingale CLT under the conditional-variance normalization](../../central-limit-theorems/martingale-clt-under-the-conditional-variance-no/tendsto-in-distribution-martingale-cond.md)

## Sources

- G. G. Roussas, "Asymptotic inference in Markov processes", *The Annals of Mathematical Statistics*, 1965, Section 4, <https://doi.org/10.1214/aoms/1177700070>.
- L. Le Cam and G. L. Yang, "Asymptotics in Statistics: Some Basic Concepts", *Springer*, 2000, Chapter 6, <https://doi.org/10.1007/978-1-4612-1166-2>.
