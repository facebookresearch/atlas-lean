# Finiteness of the lattice integral of 1/E(k) in dimension d ≥ 3 and convergence of its torus sums

In dimension $d \ge 3$ the integral of $1/(2E(k))$ over the Brillouin zone is finite and is the limit of the corresponding sums over the dual tori.

Let $d \ge 3$ and let $E(k) = \sum_{j=1}^d (1 - \cos k_j)$ be the dispersion of the [$O(N)$ model on the periodic torus](classical-o-n-model-on-the-periodic-torus.md). Put

$$
I_d = (2\pi)^{-d} \int_{(-\pi, \pi]^d} \frac{dk}{2 E(k)}.
$$

**Lemma.**

1. $I_d < \infty$.
2. $\displaystyle \lim_{\substack{L \to \infty \\ L \text{ even}}} \frac{1}{L^d} \sum_{k \in \mathbb{T}_L^{*d} \setminus \{0\}} \frac{1}{2 E(k)} = I_d.$

## Depends on

- [Classical O(N) spin model on the periodic torus](classical-o-n-model-on-the-periodic-torus.md): the dispersion $E(k)$ and the dual tori $\mathbb{T}_L^{*d}$

## Expansion

With $\hat{J}(k) = \frac{1}{d} \sum_{j=1}^d \cos k_j$, the characteristic function of the step of the simple random walk on $\mathbb{Z}^d$, one has $E(k) = d\,(1 - \hat{J}(k))$ and $1 - \hat{J}(k) \sim |k|^2/(2d)$ as $k \to 0$. The walk is transient exactly when $\int (2\pi)^{-d}\,dk\,(1 - \hat{J}(k))^{-1} < \infty$, which holds exactly when $d \ge 3$. The sums in the second part are, up to the constant factor, the values $G_L(0,0)$ of the Green's function of the walk on the torus, which converge to the integral in the transient case.

## Sources

- M. Biskup, [*Reflection positivity and phase transitions in lattice spin models*](https://arxiv.org/abs/math-ph/0610025v2), arXiv:math-ph/0610025v2 (27 April 2009), Lemma 3.1 (the walk is transient if and only if $\int (2\pi)^{-d}\,dk\,(1 - \hat{J}(k))^{-1}$ is finite) and its proof, p. 17; (3.10) and the sentence after it ($1 - \hat{J}(k) \sim C|k|^2$ as $k \to 0$, so the nearest-neighbour walk is transient if and only if $d \ge 3$), p. 17; and the statement on p. 20 that in the transient cases $G_L(0,0) = L^{-d} \sum_{k \ne 0} (1 - \hat{J}(k))^{-1}$, (3.18), converges to the integral (3.6). The source states this convergence without proof.
