# Boltzmann and Rényi entropies and Lott–Sturm–Villani distortion coefficients

On a metric measure space $(X, d, \mathfrak{m})$, relative Boltzmann entropy $\operatorname{Ent}_{\mathfrak{m}}$ and Rényi entropies $\mathcal{S}_N(\cdot | \mathfrak{m})$ ($N \in (1, \infty)$) quantify volume spreading of probability measures, while the Sturm–Lott–Villani distortion coefficients $\tau_{K, N}^{(t)}(\theta)$ encode the model-space Jacobian weighting along geodesics.

Let $(X, d, \mathfrak{m})$ be a metric measure space and let $\mu \in \mathcal{P}_2(X)$ have Lebesgue decomposition $\mu = \rho\,\mathfrak{m} + \mu^s$ with $\mu^s \perp \mathfrak{m}$.

**Relative entropies.** Assume $\mathfrak{m}$ satisfies the exponential growth bound $\int_X e^{-c d(x, x_0)^2}\,d\mathfrak{m}(x) < \infty$ for some $c > 0$ and $x_0 \in X$ (ensuring the negative part of $\rho \log \rho$ is integrable on $\mathcal{P}_2(X)$). For $N = \infty$, the **Boltzmann relative entropy** $\operatorname{Ent}_{\mathfrak{m}}(\mu)$ equals $\int_X \rho \log \rho\,d\mathfrak{m}$ when $\mu = \rho\,\mathfrak{m}$ and $(\rho \log \rho)_+ \in L^1(\mathfrak{m})$, and $+\infty$ otherwise. For finite $N \in (1, \infty)$, the **$N$-Rényi entropy** is

$$\mathcal{S}_N(\mu \mid \mathfrak{m}) = -\int_X \rho(x)^{1 - 1/N}\,d\mathfrak{m}(x) \in [-\infty, 0].$$

**Distortion coefficients.** For $K \in \mathbb{R}$, $N \in (1, \infty)$, $t \in [0, 1]$, and $\theta \ge 0$, define $\sigma_{K, N-1}^{(t)}(\theta)$ to be $t$ if $K = 0$ or $\theta = 0$, $\sin(t\theta\sqrt{K/(N-1)}) / \sin(\theta\sqrt{K/(N-1)})$ if $K > 0$ and $\theta\sqrt{K/(N-1)} < \pi$ (and $+\infty$ if $\theta\sqrt{K/(N-1)} \ge \pi$), and $\sinh(t\theta\sqrt{-K/(N-1)}) / \sinh(\theta\sqrt{-K/(N-1)})$ if $K < 0$. The **distortion coefficient** is

$$\tau_{K, N}^{(t)}(\theta) = t^{1/N} \left(\sigma_{K, N-1}^{(t)}(\theta)\right)^{1 - 1/N}.$$

## Depends on

- [Metric measure space and quadratic Wasserstein geodesics](metric-measure-space-and-quadratic-wasserstein-space.md)

## Proof depends on

- [Metric measure space and quadratic Wasserstein geodesics](metric-measure-space-and-quadratic-wasserstein-space.md)

## Sources

- K.-T. Sturm, [*On the geometry of metric measure spaces. II*](https://doi.org/10.1007/s11511-006-0003-7), Acta Math. 196 (2006), 133–177, §1, Definition 1.1 and Eq. (1.1).
- C. Villani, [*Optimal Transport: Old and New*](https://doi.org/10.1007/978-3-540-71050-9), Springer Grundlehren 338, 2009, Ch. 14 and Ch. 29, Definition 29.8.
