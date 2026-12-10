# Coifman–Lafon density-bias cancellation theorem

The infinitesimal generator of the Coifman–Lafon $\alpha$-normalized diffusion operator converges as $\varepsilon \downarrow 0$ to $-\Delta_M f - \frac{2(1 - \alpha)}{p} \langle \nabla_M p, \nabla_M f\rangle_g$, so setting $\alpha = 1$ cancels all sampling-density bias and recovers the intrinsic Laplace–Beltrami operator regardless of $p$.

Let $M \subset \mathbb{R}^D$ be a smooth, compact, connected $m$-dimensional Riemannian submanifold without boundary, let $p \in C^3(M)$ be a strictly positive probability density on $M$, and let $P_{\varepsilon, \alpha}$ be the [Coifman–Lafon anisotropic diffusion operator](coifman-lafon-anisotropic-diffusion-kernel.md) built from a smooth radial kernel $\eta$ with finite moments $m_0, m_2 > 0$ (set $C_\eta = m_2 / (2 m_0) > 0$; for $\eta(r) = \exp(-r^2/4)$, $C_\eta = 1$). Then for every $f \in C^3(M)$, every $x \in M$, and every $\alpha \in [0, 1]$,

$$\lim_{\varepsilon \downarrow 0} \frac{f(x) - (P_{\varepsilon, \alpha} f)(x)}{\varepsilon^2} = C_\eta\left(-\Delta_M f(x) - \frac{2(1 - \alpha)}{p(x)}\, \langle \nabla_M p(x), \nabla_M f(x)\rangle_g\right),$$

where $\Delta_M = \operatorname{div}_g \circ \operatorname{grad}_g$ is the [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md). The three distinguished values of $\alpha$ separate sampling density from intrinsic geometry:

- $\alpha = 0$: classical random-walk graph Laplacian limit $-C_\eta(\Delta_M f + 2\langle \nabla_M \log p, \nabla_M f\rangle_g)$;
- $\alpha = 1/2$: Fokker–Planck (backward Kolmogorov) generator $-C_\eta(\Delta_M f + \langle \nabla_M \log p, \nabla_M f\rangle_g)$ of Langevin diffusion with invariant density $p$;
- $\alpha = 1$: exact density-bias cancellation recovering the intrinsic Laplace–Beltrami operator $-C_\eta\, \Delta_M f$, independent of the non-uniform sampling density $p$.

## Depends on

- [Coifman–Lafon anisotropic diffusion kernel and Markov operator](coifman-lafon-anisotropic-diffusion-kernel.md)
- [Second-order asymptotic expansion of localized kernel integrals on a submanifold](local-exponential-chart-kernel-expansion.md)
- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Proof depends on

- [Second-order asymptotic expansion of localized kernel integrals on a submanifold](local-exponential-chart-kernel-expansion.md)
- [Pointwise convergence of graph Laplacians under non-uniform sampling density](non-uniform-density-weighted-laplacian-limit.md)

## Sources

- R. R. Coifman and S. Lafon, [Diffusion maps](https://doi.org/10.1016/j.acha.2006.04.006), *Applied and Computational Harmonic Analysis* 21 (2006), 5–30, Proposition 3 and §3.2 (pp. 12–15).
