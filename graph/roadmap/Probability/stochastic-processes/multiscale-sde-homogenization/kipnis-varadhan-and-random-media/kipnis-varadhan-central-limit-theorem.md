# Kipnis–Varadhan central limit theorem for reversible Markov processes

For a stationary ergodic reversible Markov process and any mean-zero $V \in L^2(\mu)$ with finite $\mathcal{H}_{-1}$ norm, the diffusively rescaled additive functional $\varepsilon \int_0^{t/\varepsilon^2} V(X_s)\,ds$ converges in law to Brownian motion with variance $2\|V\|_{-1}^2$.

Let $(X_t)_{t \ge 0}$ be a stationary, ergodic, reversible Markov process with right-continuous paths on a Polish state space $(E, \mu)$ and self-adjoint nonpositive generator $\mathcal{L}$ on $L^2(\mu)$. Let $V \in L^2(\mu)$ satisfy $\int_E V\,d\mu = 0$ and the Kipnis–Varadhan finite-variance condition

$$
\sigma_V^2 := 2 \|V\|_{-1}^2 = 2 \lim_{\lambda \downarrow 0} \bigl\langle V, (\lambda - \mathcal{L})^{-1} V \bigr\rangle_\mu < \infty.
$$

**Theorem (Kipnis–Varadhan invariance principle).** Define the rescaled additive functional $Z^\varepsilon_t := \varepsilon \int_0^{t/\varepsilon^2} V(X_s)\,ds$ for $\varepsilon > 0$ and $t \ge 0$. Then:

1. $\lim_{t \to \infty} t^{-1} \mathbb{E}_\mu\bigl[\bigl(\int_0^t V(X_s)\,ds\bigr)^2\bigr] = \sigma_V^2$;
2. for every $T > 0$, as $\varepsilon \downarrow 0$ the process $(Z^\varepsilon_t)_{t \in [0, T]}$ converges weakly under $\mathbb{P}_\mu$ in $C([0, T], \mathbb{R})$ to $(\sigma_V B_t)_{t \in [0, T]}$, where $B$ is a standard one-dimensional Brownian motion (degenerate to the zero process when $\sigma_V = 0$).

Unlike Poisson-equation central limit theorems requiring $V$ in the range of $\mathcal{L}$ or a spectral gap, the Kipnis–Varadhan theorem requires only the weaker $\mathcal{H}_{-1}$ integrability condition $\int_0^\infty \lambda^{-1}\,e_V(d\lambda) < \infty$.

## Depends on

- [Kipnis–Varadhan resolvent approximation and martingale decomposition](resolvent-approximation-and-martingale-decomposition.md)
- [Multidimensional Brownian motion](../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Martingale CLT under the Lindeberg condition](../../../central-limit-theorems/mcleish-s-martingale-central-limit-theorem/tendsto-in-distribution-martingale-linde.md)
- [Tightness plus finite-dimensional convergence gives weak convergence](../../../convergence-of-measures/weak-convergence-in-the-space-of-continuous-func/tendsto-continuous-path-of-tight-of-fins.md)

## Proof depends on

- [Kipnis–Varadhan resolvent approximation and martingale decomposition](resolvent-approximation-and-martingale-decomposition.md)
- [Martingale CLT under the Lindeberg condition](../../../central-limit-theorems/mcleish-s-martingale-central-limit-theorem/tendsto-in-distribution-martingale-linde.md)
- [Tightness plus finite-dimensional convergence gives weak convergence](../../../convergence-of-measures/weak-convergence-in-the-space-of-continuous-func/tendsto-continuous-path-of-tight-of-fins.md)

## Sources

- C. Kipnis and S. R. S. Varadhan, *Central limit theorem for additive functionals of reversible Markov processes and applications to simple exclusions*, Comm. Math. Phys. 104 (1986), 1–19, Theorem 1.8 and Theorem 1.9, [Springer](https://doi.org/10.1007/BF01210789).
- T. Komorowski, C. Landim, and S. Olla, *Fluctuations in Markov Processes: Time Symmetry and Martingale Approximation*, Grundlehren der mathematischen Wissenschaften 345, Springer (2012), Chapter 2, Theorem 2.32, [Springer](https://doi.org/10.1007/978-3-642-29880-6).
