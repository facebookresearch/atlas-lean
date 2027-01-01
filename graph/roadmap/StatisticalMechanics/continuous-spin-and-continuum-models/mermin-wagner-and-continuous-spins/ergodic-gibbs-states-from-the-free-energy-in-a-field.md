# Translation-invariant ergodic Gibbs states from the free energy in a field

For the nearest-neighbour $O(N)$ model, the one-sided derivatives at zero field of the torus free energy of a local observable bound its mean in every translation-invariant Gibbs measure, and are attained by translation-invariant ergodic Gibbs measures.

Let $d \ge 1$, $N \ge 1$ and $\beta > 0$. Let $\mathcal{G}_\beta$ be the set of infinite-volume Gibbs measures, in the sense of the [Dobrushin–Lanford–Ruelle equations](../../ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/gibbs-specification-and-dlr-equation.md), of the nearest-neighbour $O(N)$ model on $\mathbb{Z}^d$ at inverse temperature $\beta$: single-spin space $\mathbb{S}^{N-1}$ with its normalized surface measure $\lambda$, and the pair interaction $-S_x \cdot S_y$ for $\|x - y\|_1 = 1$. Let $\tau_x$ be the shift of configurations by $x \in \mathbb{Z}^d$, and let $g$ be a bounded measurable function of finitely many spins. For $L$ larger than the diameter of the set of sites on which $g$ depends, regard $g \circ \tau_x$ as a function on the configurations of the [torus](classical-o-n-model-on-the-periodic-torus.md) $\mathbb{T}_L^d$ by periodic identification.

**Theorem.**

1. For every $h \in \mathbb{R}$ the limit

$$
f(h) = \lim_{\substack{L \to \infty \\ L \text{ even}}} \frac{1}{L^d} \log \Big\langle \exp\Big(h \sum_{x \in \mathbb{T}_L^d} g \circ \tau_x\Big) \Big\rangle_{L,\beta}
$$

exists, and $f$ is convex.

2. Every translation-invariant $\mu \in \mathcal{G}_\beta$ satisfies

$$
\frac{\partial f}{\partial h^-}(0) \le \int g \, d\mu \le \frac{\partial f}{\partial h^+}(0).
$$

3. There exist translation-invariant ergodic measures $\mu_\pm \in \mathcal{G}_\beta$ with $\int g \, d\mu_\pm = \frac{\partial f}{\partial h^\pm}(0)$.

## Depends on

- [Classical O(N) spin model on the periodic torus](classical-o-n-model-on-the-periodic-torus.md): the torus Gibbs measures $\mu_{L,\beta}$
- [Gibbs specifications and the general DLR equation](../../ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/gibbs-specification-and-dlr-equation.md): the infinite-volume Gibbs measures $\mathcal{G}_\beta$

## Background

- [Classical O(N) spin model on Z^d](classical-on-lattice-spin-model.md): the $O(N)$ Gibbs specification for $N \ge 2$ with general couplings and a field

## Expansion

The limit in the first part exists by a subadditivity argument and is the same for Gibbs measures with any boundary conditions; convexity follows from Hölder's inequality. For the second part, $h \mapsto \log \int \exp(h \sum_{x \in \Lambda_L} g \circ \tau_x)\, d\mu$ is convex for a translation-invariant $\mu \in \mathcal{G}_\beta$ and a box $\Lambda_L$, which gives $f(h) - f(0) \ge h \int g \, d\mu$ for $h > 0$ after dividing by $|\Lambda_L|$ and letting $L \to \infty$, and the analogous inequality for $h < 0$. For the third part, a weak limit as $h \downarrow 0$ of translation-invariant Gibbs measures for the Hamiltonian with the added term $-(h/\beta) \sum_x g \circ \tau_x$ gives $\mu_+ \in \mathcal{G}_\beta$ with $\int g \, d\mu_+ \ge \frac{\partial f}{\partial h^+}(0)$, hence equality by the second part. The pointwise ergodic theorem, together with a large-deviation estimate that uses the limit in the first part, shows that the ergodic components of $\mu_+$ are Gibbs measures with the same mean of $g$, so $\mu_+$ may be taken ergodic. The measure $\mu_-$ is obtained in the same way.

## Sources

- M. Biskup, [*Reflection positivity and phase transitions in lattice spin models*](https://arxiv.org/abs/math-ph/0610025v2), arXiv:math-ph/0610025v2 (27 April 2009), Theorem 2.5, pp. 12–14, and the comment after its proof, p. 14. The source states the theorem for translation-invariant, absolutely summable interactions on a compact spin space, with torus measures defined by periodization of the couplings ((2.23)–(2.26), pp. 11–12), and outlines the proof of the first part (p. 13, "main idea"). The nearest-neighbour $O(N)$ model is the case of the $O(n)$ model of its §2.2, Example (1).
