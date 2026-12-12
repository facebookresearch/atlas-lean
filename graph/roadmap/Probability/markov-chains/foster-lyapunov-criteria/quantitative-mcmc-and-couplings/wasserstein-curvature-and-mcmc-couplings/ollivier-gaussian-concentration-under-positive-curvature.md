# Gaussian concentration under positive Ollivier–Ricci curvature

If a Markov kernel has uniformly positive Ollivier–Ricci curvature $\kappa > 0$, bounded granularity $\sigma_\infty$, and Lipschitz local variance $D_x^2 = \sigma(x)^2 / (n_x \kappa)$, then both its invariant law $\pi$ and empirical MCMC averages satisfy Gaussian-to-exponential concentration.

Let $(E, d)$ be a Polish metric space and let $P$ be a Markov transition kernel with Ollivier–Ricci curvature $\kappa(x, y) \ge \kappa > 0$ for all distinct $x, y \in E$ and unique invariant probability measure $\pi \in \mathcal{P}_1(E)$. Define the local spread $\sigma(x)^2 := \frac{1}{2} \iint d(y, z)^2 \, P(x, dy) P(x, dz)$, the local dimension $n_x := \inf_{f \, 1\text{-Lip}} \sigma(x)^2 / \operatorname{Var}_{P(x,\cdot)}(f) \ge 1$, the granularity $\sigma_\infty := \frac{1}{2} \sup_{x \in E} \operatorname{diam}(\operatorname{supp} P(x, \cdot)) < \infty$, and the local and stationary variance proxies $D_x^2 := \sigma(x)^2 / (n_x \kappa)$ and $D^2 := \int_E D_x^2 \, \pi(dx)$.

1. (Stationary concentration, Ollivier Theorem 33) Suppose $x \mapsto D_x^2$ is $C$-Lipschitz and set $t_{\max} := D^2 / \max(\sigma_\infty, 2C/3)$. Then for every $1$-Lipschitz function $f : E \to \mathbb{R}$,

$$
\pi\bigl(\{x \in E : f(x) - \pi(f) > t\}\bigr) \le \begin{cases} \exp\bigl(-t^2 / (6 D^2)\bigr), & 0 < t \le t_{\max}, \\ \exp\bigl(-t / (6 \max(\sigma_\infty, 2C/3))\bigr), & t > t_{\max}. \end{cases}
$$

2. (Empirical-mean variance and concentration, Joulin–Ollivier Theorems 2 and 4) For a chain started at $x \in E$ with burn-in $T_0 \ge 0$, horizon $T \ge 1$, and empirical mean $\hat{\pi}(f) := \frac{1}{T} \sum_{t=T_0+1}^{T_0+T} f(X_t)$, setting $S_{\sup} := \sup_{y \in E} \frac{\sigma(y)^2}{n_y \kappa} < \infty$ gives

$$
\operatorname{Var}_x\bigl(\hat{\pi}(f)\bigr) \le \frac{\|f\|_{\mathrm{Lip}}^2}{\kappa T} \left(1 + \frac{\mathbf{1}_{T_0 > 0}}{\kappa T}\right) S_{\sup},
$$

and with $V^2 := \frac{1}{\kappa T}\bigl(1 + \frac{T_0}{T}\bigr) S_{\sup}$ and $r_{\max} := 4 \kappa T V^2 / (3 \sigma_\infty)$, $\mathbb{P}_x(|\hat{\pi}(f) - \mathbb{E}_x \hat{\pi}(f)| > r \|f\|_{\mathrm{Lip}}) \le 2 \exp(-r^2 / (16 V^2))$ for $r \in (0, r_{\max})$ and $2 \exp(-\kappa T r / (12 \sigma_\infty))$ for $r \ge r_{\max}$.

## Depends on

- [Positive Ollivier–Ricci curvature implies spectral gap and ergodicity](ollivier-ricci-spectral-gap-and-uniqueness.md)
- [Wasserstein distance of order $p$](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Proof depends on

- [Positive Ollivier–Ricci curvature implies spectral gap and ergodicity](ollivier-ricci-spectral-gap-and-uniqueness.md)
- [Kantorovich–Rubinstein formula](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/kantorovich-rubinstein-formula/wasserstein-one-eq-i-sup-lipschitz.md)
- [Optional stopping for submartingales at a bounded stopping time](../../../../martingales/optional-stopping-theorem/bounded-optional-stopping.md)

## Expansion

Decompose into: (a) one-step Laplace transform bound $\int e^{\lambda f(y)} P(x, dy) \le \exp(\lambda Pf(x) + \lambda^2 \sigma(x)^2 / n_x)$ for Lipschitz $f$ on bounded jumps using local dimension $n_x$; (b) inductive Laplace iteration with $C$-Lipschitz $D_x^2$ to obtain Ollivier's stationary Gaussian-to-exponential tail at scale $6 D^2$; and (c) the Joulin–Ollivier martingale-difference decomposition for empirical MCMC averages $\hat{\pi}(f)$ with burn-in $T_0$ and initial point $x$ (Theorems 2 and 4).

## Sources

- Y. Ollivier, *Ricci curvature of Markov chains on metric spaces*, Journal of Functional Analysis 256(3) (2009), 810–864, Theorem 33, [DOI:10.1016/j.jfa.2008.11.001](https://doi.org/10.1016/j.jfa.2008.11.001).
- A. Joulin and Y. Ollivier, *Curvature, concentration and error estimates for Markov chain Monte Carlo*, Annals of Probability 38(6) (2010), 2418–2442, Theorems 2 and 4, [DOI:10.1214/10-AOP541](https://doi.org/10.1214/10-AOP541).
