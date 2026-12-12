# Pfister's relative-entropy bound for slowly varying spin rotations

For any Gibbs state $\mu$ of a zero-field $O(N)$ lattice model and any finitely supported angle profile $\theta : \mathbb{Z}^d \to \mathbb{R}$, the relative entropy between $\mu$ and its rotated image $T_\theta \mu$ is bounded by the quadratic Dirichlet energy of $\theta$.

Let $d \ge 1$, $N \ge 2$, $\beta > 0$, and let $\mu \in \mathcal{G}(\gamma_{\beta,0})$ be any infinite-volume Gibbs state of the zero-field classical $O(N)$ model on $\mathbb{Z}^d$ with symmetric nonnegative coupling $J$ satisfying $\sum_{x} J(x) < \infty$. Fix a two-dimensional rotation plane in $\mathbb{R}^N$ and let $R(\alpha) \in SO(N)$ denote rotation by angle $\alpha \in \mathbb{R}$ in that plane (acting as the identity on the orthogonal complement).

For any finitely supported angle field $\theta : \mathbb{Z}^d \to \mathbb{R}$ (with support $S = \{x : \theta_x \neq 0\} \Subset \mathbb{Z}^d$), define the local spin-rotation map $(T_\theta \omega)_x = R(\theta_x) \omega_x$ on $\Omega$.

**Lemma (Pfister, 1981).** The pushed-forward measures $T_\theta \mu$ and $T_{-\theta} \mu$ are mutually absolutely continuous with respect to $\mu$, and their symmetrized Kullback–Leibler divergence satisfies

$$
D_{\mathrm{KL}}(\mu \,\|\, T_\theta \mu) + D_{\mathrm{KL}}(\mu \,\|\, T_{-\theta} \mu) \le \beta \sum_{\{x, y\} \subset \mathbb{Z}^d} J(x - y)\, (\theta_x - \theta_y)^2.
$$

Consequently, for any bounded measurable observable $f : \Omega \to [0, 1]$ depending only on spins inside a finite region $\Lambda$ on which $\theta_x \equiv \alpha$ is constant, Pinsker's inequality yields

$$
\Big|\int f \circ T_\alpha\, d\mu - \int f\, d\mu\Big| \le \sqrt{\frac{\beta}{2} \sum_{\{x, y\}} J(x - y)\, (\theta_x - \theta_y)^2}.
$$

## Depends on

- [Classical O(N) spin model on Z^d](classical-on-lattice-spin-model.md): zero-field classical $O(N)$ Gibbs state $\mu$ and couplings $J$
- [Pinsker's inequality, square-root form](../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/total-variation-dist-le-sqrt-kl-div.md): Pinsker's inequality bounding total-variation distance by $\sqrt{\frac{1}{2} D_{\mathrm{KL}}}$

## Proof depends on

- [Classical O(N) spin model on Z^d](classical-on-lattice-spin-model.md): finite-volume $O(N)$-invariance of the sphere product measure $\lambda^{\otimes \Lambda}$
- [Pinsker's inequality, square-root form](../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/total-variation-dist-le-sqrt-kl-div.md): Pinsker's inequality applied to the symmetrized relative-entropy bound

## Background

- [Gibbs variational principle](../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/is-greatest-integral-sub-kl-div.md): variational duality for Kullback–Leibler divergence

## Sources

- C.-E. Pfister, "On the symmetry of the Gibbs states in two-dimensional lattice systems", *Communications in Mathematical Physics* 79 (1981), 181–188, Lemma 3.1, [doi:10.1007/BF01942060](https://doi.org/10.1007/BF01942060).
- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Lemma 9.4, [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
