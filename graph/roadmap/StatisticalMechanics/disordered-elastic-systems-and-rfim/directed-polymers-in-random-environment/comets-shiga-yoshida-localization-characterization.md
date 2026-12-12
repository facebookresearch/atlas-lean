# Comets–Shiga–Yoshida replica-overlap localization theorem

The Comets–Shiga–Yoshida theorem characterizes strong disorder of a directed polymer exactly by divergence of the cumulative replica-overlap series $\sum_{n=1}^\infty I_n = \infty$, linking $W_\infty(\beta) = 0$ directly to macroscopic path localization.

Let $d \ge 1$ and $\beta > 0$, and let $(\omega(i, x))_{i \ge 1,\, x \in \mathbb{Z}^d}$ be an i.i.d. non-degenerate environment with $\lambda(\beta) = \log \mathbb{E}[e^{\beta \omega(1, 0)}] < \infty$ for all $\beta \in \mathbb{R}$. For each $n \ge 1$, let $\mu_{n - 1, \beta}^{\omega}(S_n = x) = \frac{1}{2d}\sum_{\|y - x\|_1 = 1} \mu_{n - 1, \beta}^{\omega}(S_{n - 1} = y)$ be the one-step-ahead quenched endpoint law (measurable with respect to $\mathcal{F}_{n - 1}$), and define the *predicted step-$n$ replica overlap* and *maximum predicted site weight*

$$
I_n := \mu_{n - 1, \beta}^{\omega, \otimes 2}\bigl(S_n = S'_n\bigr) = \sum_{x \in \mathbb{Z}^d} \mu_{n - 1, \beta}^{\omega}(S_n = x)^2 \in (0, 1],
\qquad
J_n := \max_{x \in \mathbb{Z}^d} \mu_{n - 1, \beta}^{\omega}(S_n = x) \in [I_n, \sqrt{I_n}].
$$

**Theorem (Comets–Shiga–Yoshida, 2003, Theorem 2.1).** For every dimension $d \ge 1$ and every $\beta > 0$, the following events coincide $\mathbb{P}$-almost surely:

$$
\bigl\{W_\infty(\beta) = 0\bigr\} = \biggl\{\sum_{n = 1}^{\infty} I_n = \infty\biggr\} \qquad \mathbb{P}\text{-a.s.}
$$

Consequently, by the zero–one dichotomy:

1. Strong disorder ($W_\infty(\beta) = 0$ a.s.) holds if and only if $\sum_{n=1}^{\infty} I_n = \infty$ almost surely.
2. In particular, under *very strong disorder* ($p(\beta) < \lambda(\beta)$), there exists a deterministic constant $c(\beta) > 0$ depending on the environment law and $\beta$ such that the time-averaged replica overlap and favorite-site probability remain strictly positive:

$$
\liminf_{n \to \infty} \frac{1}{n} \sum_{k = 1}^{n} I_k \ge c(\beta) > 0,
\qquad
\liminf_{n \to \infty} \frac{1}{n} \sum_{k = 1}^{n} J_k \ge c(\beta) > 0
\qquad \mathbb{P}\text{-a.s.}
$$

This establishes macroscopic *path localization* under very strong disorder ($p(\beta) < \lambda(\beta)$): a positive fraction of the polymer's quenched mass concentrates on single favorite sites, in sharp contrast to the diffusive $O(n^{-d/2})$ spread of the simple random walk.

*Proof idea.* Writing $W_n / W_{n-1} = 1 + \sum_{x \in \mathbb{Z}^d} \mu_{n-1, \beta}^\omega(S_n = x)\, \eta_n(x)$ with mean-zero i.i.d. $\eta_n(x) = e^{\beta \omega(n, x) - \lambda(\beta)} - 1$ independent of $\mathcal{F}_{n - 1}$, the conditional variance of the martingale increment $\log W_n - \log W_{n-1}$ (or of $W_n^\theta - W_{n-1}^\theta$ for $\theta \in (0, 1)$) is comparable to $I_n = \sum_x \mu_{n-1, \beta}^\omega(S_n = x)^2$. Doob's decomposition of the supermartingale $W_n^\theta$ equates $\{W_\infty = 0\}$ with divergence of the predictable compensator $\sum_{n=1}^\infty I_n$.

## Depends on

- [Directed polymer partition function and Gibbs measure](directed-polymer-partition-function.md): quenched polymer measure $\mu_{n,\beta}^\omega$ and normalized partition function $W_n(\beta)$
- [Normalized partition-function martingale and zero–one dichotomy](normalized-partition-function-martingale.md): almost-sure limit $W_\infty(\beta)$ and zero–one dichotomy
- [Quenched free energy of directed polymers and annealed bound](quenched-free-energy-and-superadditivity.md): quenched free energy $p(\beta)$ and very strong disorder $p(\beta) < \lambda(\beta)$

## Proof depends on

- [Normalized partition-function martingale and zero–one dichotomy](normalized-partition-function-martingale.md): martingale increment representation of $W_n(\beta) / W_{n-1}(\beta)$
- [Martingale almost-sure convergence theorem](../../../Probability/martingales/martingale-convergence-theorems/exists-ae-tendsto-of-pos-part-bdd-2.md): Doob's martingale convergence theorem applied to the supermartingale $W_n(\beta)^\theta$

## Sources

- F. Comets, T. Shiga, and N. Yoshida, "Directed polymers in a random environment: path localization and strong disorder", *Bernoulli* 9 (2003), 705–723, Theorem 2.1 and Proposition 2.6, [doi:10.3150/bj/1066223275](https://doi.org/10.3150/bj/1066223275).
- F. Comets, *Directed Polymers in Random Environments*, LNM 2175, Springer, 2017, Chapter 5, Theorem 5.1 and Theorem 5.2, [doi:10.1007/978-3-319-50487-2](https://doi.org/10.1007/978-3-319-50487-2).
