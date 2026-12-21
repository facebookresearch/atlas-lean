# Langevin dynamics for a spiked isotropic spin-glass Hamiltonian on the sphere

Ben Arous, Gheissari and Jagannath study the recovery of a planted direction $e_1$ by Langevin dynamics and gradient descent for an isotropic Gaussian spin-glass Hamiltonian on the sphere $\mathcal S^N$ of radius $\sqrt N$ plus a spike $-N\lambda\, m_N(x)^k$ in the correlation $m_N(x) = x_1/\sqrt N$.

**Definition (Ben Arous–Gheissari–Jagannath).** For $N \ge 1$ let $\mathcal S^N = \{x \in \mathbb R^N : |x| = \sqrt N\}$, with normalized volume measure $dx$, and let $e_1$ be the first standard basis vector of $\mathbb R^N$.

- **Noise.** Fix a function $\xi(t) = \sum_p a_p^2 t^p$ with $\xi(1 + \varepsilon) < \infty$ for some $\varepsilon > 0$. The noise $H_0$ is a centered Gaussian process on $\mathcal S^N$ with covariance $\operatorname{Cov}(H_0(x), H_0(y)) = N\xi\bigl((x, y)/N\bigr)$, where $(\cdot, \cdot)$ is the Euclidean inner product; $\mathbb P$ denotes its law.
- **Spike.** The *correlation* is $m_N(x) = (x, e_1)/\sqrt N = x_1/\sqrt N$. For an integer $k \ge 1$ and a signal-to-noise ratio $\lambda \ge 0$, the Hamiltonian is

    $$H(x) = H_0(x) - N\lambda\, m_N(x)^k.$$

- **Dynamics.** For an inverse temperature $\beta \in (0, \infty)$, the *Langevin dynamics* $X_t^\beta$ started at $x$ solves

    $$dX_t^\beta = \sqrt 2\, dB_t - \beta \nabla H(X_t^\beta)\, dt, \qquad X_0^\beta = x,$$

    with $B_t$ Brownian motion on $\mathcal S^N$ and $\nabla$ the [spherical gradient](../kac-rice-and-random-landscapes/riemannian-gradient-and-hessian-on-the-sphere.md), in the sense of the well-posed martingale problem. For $\beta = \infty$, *gradient descent* $X_t^\infty$ solves $dX_t^\infty = -\nabla H(X_t^\infty)\, dt$, $X_0^\infty = x$. $Q_x$ denotes the law of $X^\beta$ started at $x$; for $\beta = \infty$ it is the Dirac mass on the trajectory of $X^\infty$.
- **Generators.** The generator of the dynamics is $L_\beta = \Delta - \beta\langle \nabla H, \nabla \cdot\rangle$ for $\beta \in (0, \infty)$ and $L_\infty = -\langle \nabla H, \nabla \cdot\rangle$, with $\Delta$ the Laplacian of $\mathcal S^N$ and $\langle\cdot,\cdot\rangle$ its metric. The *pure-noise* generator $L_{0,\beta}$ is defined in the same way with $H_0$ in place of $H$, and $e^{tL_{0,\beta}}$ is its semigroup.

## Depends on

- [Riemannian gradient and Hessian on the sphere](../kac-rice-and-random-landscapes/riemannian-gradient-and-hessian-on-the-sphere.md)
- [Laplace–Beltrami operator](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): the Laplacian $\Delta$ of $\mathcal S^N$ in the generators
- [Martingale problems](../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md): the well-posed martingale problem that defines the dynamics

## Background

- [Isotropic Gaussian random fields on the high-dimensional sphere](../kac-rice-and-random-landscapes/isotropic-gaussian-fields-on-the-sphere.md): the mixed spherical spin-glass Hamiltonian, the case of this noise whose mixture $\xi$ has only terms of degree $p \ge 2$

## Remarks

The source's claims beyond the statement above. Of the exponent of the spike: "where $k \geq 1$ is not necessarily integer" (§1). "The case $\xi(t) = t^k$ and integer $k \ge 2$, corresponds to the setting of (1.1)", the maximum-likelihood risk of a single observation of a spiked Gaussian $k$-tensor (§1). "It is classical [35] that the largest class of such $\xi$ is of the form $\xi(t) = \sum_p a_p^2 t^p$ with $\xi(1 + \epsilon) < \infty$ for some $\epsilon > 0$" (§1, footnote 1). "As $H$ is $C^1$, this martingale problem is well-posed so that $X_t^\beta$ is well-defined", and "on the complement of the set $m_N(x) = 0$, $\nabla H$ is locally Lipschitz so that $X_t^\infty$ is locally well-posed (in time) by the Picard-Lindelof theorem" (§2).

## Sources

- G. Ben Arous, R. Gheissari and A. Jagannath, "Algorithmic thresholds for tensor PCA", *The Annals of Probability* 48 (2020), 2052–2087, [doi:10.1214/19-AOP1415](https://doi.org/10.1214/19-AOP1415); numbering of arXiv:1808.00921v2 ([arXiv](https://arxiv.org/abs/1808.00921v2)): §1, (1.2)–(1.5), and §2, (2.1)–(2.4).
