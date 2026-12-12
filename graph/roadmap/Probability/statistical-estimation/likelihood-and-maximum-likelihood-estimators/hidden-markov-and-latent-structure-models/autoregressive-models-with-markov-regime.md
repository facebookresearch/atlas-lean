# Autoregressive models with Markov regime

An autoregressive model with Markov regime of order $s \ge 0$ (for $s = 0$, a hidden Markov model) is given by the following data.
- A separable compact metrizable space $\mathsf X$ with its Borel $\sigma$-field and a probability measure $\mu$ on it.
- A separable space $\mathsf Y$ metrizable by a complete metric, with a $\sigma$-finite measure $\nu$ on its Borel $\sigma$-field.
- A compact parameter set $\Theta \subset \mathbb R^p$.
- For each $\theta \in \Theta$, transition densities $q_\theta(x, x')$ with respect to $\mu$ and conditional densities $g_\theta(y' \mid \bar y, x)$ with respect to $\nu$, where $\bar y \in \mathsf Y^s$.

The regime $(X_k)_{k \ge 0}$ is a homogeneous Markov chain on $\mathsf X$ with kernel $Q_\theta(x, dx') = q_\theta(x, x')\,\mu(dx')$. Given the regime and the past observations, each observation $Y_n$ is independent of the earlier regimes and of the observations before $Y_{n-s}$, with density $g_\theta(\cdot \mid Y_{n-1}, \dots, Y_{n-s}, X_n)$. The pair $Z_k = (X_k, Y_k, \dots, Y_{k-s+1})$ is then a Markov chain on $\mathsf X \times \mathsf Y^s$.

The conditions of Douc, Moulines and Rydén (2004) on such a model are the following.
- **(A1)** $0 < \inf_\theta \inf_{x, x'} q_\theta(x, x')$ and $\sup_\theta \sup_{x, x'} q_\theta(x, x') < \infty$. Moreover, for all $y'$ and $\bar y$, $\int g_\theta(y' \mid \bar y, x)\,\mu(dx)$ is bounded away from $0$ and from $\infty$ uniformly in $\theta$.
- **(A2)** For every $\theta$, the chain $(Z_k)$ is positive Harris recurrent and aperiodic, with invariant distribution $\pi_\theta$.
- **(A3)** $\sup_{\theta, \bar y, y, x} g_\theta(y \mid \bar y, x) < \infty$, and $\log$ of $\inf_\theta \int g_\theta(Y_1 \mid \bar Y_0, x)\,\mu(dx)$ is integrable under the stationary law at the true parameter $\theta^*$.
- **(A4)** $\theta \mapsto q_\theta(x, x')$ and $\theta \mapsto g_\theta(y' \mid \bar y, x)$ are continuous.
- **(A5)** $\theta = \theta^*$ if and only if the stationary laws of the observation sequence under $\theta$ and $\theta^*$ coincide.
- **(A6)–(A8)**, on a neighbourhood $G$ of $\theta^*$:
  - $q_\theta$ and $g_\theta$ are twice continuously differentiable in $\theta$.
  - The first and second derivatives of $\log q_\theta$ are bounded, and those of $\log g_\theta(Y_1 \mid \bar Y_0, x)$ have finite second and first moments respectively, uniformly in $\theta \in G$ and $x$.
  - $g_\theta$ and its first two derivatives have integrable dominating functions.

(Douc, Moulines and Rydén 2004, Section 2 and the assumptions of Sections 4 to 6.)

## Sources

- R. Douc, É. Moulines and T. Rydén, Asymptotic properties of the maximum likelihood estimator in autoregressive models with Markov regime, Ann. Statist. 32 (2004), 2254–2304; arXiv:math/0503681, Section 1 and Section 2 with (A1)–(A3), (A4) in Section 4, (A5) in Section 5 and (A6)–(A8) in Section 6. <https://arxiv.org/abs/math/0503681>
