# Gaussian domination for the O(N) model on the periodic torus

Shifting the gradient of the spin field by an arbitrary real vector field cannot increase the partition function of the nearest-neighbour $O(N)$ model on the periodic torus.

Let $d \ge 1$, $N \ge 1$, let $L \ge 2$ be even and let $\beta \ge 0$. For a vector field $h = (h_x)_{x \in \mathbb{T}_L^d}$ with $h_x \in \mathbb{R}^N$, put

$$
Z_L(h) = \int \exp\Big(-\frac{\beta}{2} \sum_{x \in \mathbb{T}_L^d} \sum_{j=1}^{d} \big| S_x - S_{x + e_j} + h_x - h_{x + e_j} \big|_2^2 \Big) \prod_{x \in \mathbb{T}_L^d} \lambda(dS_x),
$$

with the bonds, the single-spin space $\mathbb{S}^{N-1}$ and its measure $\lambda$ as in the [$O(N)$ model on the periodic torus](classical-o-n-model-on-the-periodic-torus.md). Since $|S_x - S_y|_2^2 = 2 - 2 S_x \cdot S_y$, one has $Z_L(0) = e^{-\beta d L^d} Z_{L,\beta}$, with $Z_{L,\beta}$ the partition function of that model.

**Theorem (Gaussian domination).** For every $h \in (\mathbb{R}^N)^{\mathbb{T}_L^d}$,

$$
Z_L(h) \le Z_L(0).
$$

## Depends on

- [Classical O(N) spin model on the periodic torus](classical-o-n-model-on-the-periodic-torus.md): the torus bonds, single-spin measure and Gibbs weight

## Proof depends on

- [Reflection positivity of the O(N) Gibbs measure on the periodic torus](reflection-positivity-of-the-o-n-torus-measure.md): the Cauchy–Schwarz inequality for reflections through bonds

## Expansion

Replacing $S_x$ by $S_x + h_x$ keeps the structure of the Hamiltonian, $A + \vartheta B + \sum_\alpha C_\alpha\,\vartheta D_\alpha$, for each reflection through bonds, so the Cauchy–Schwarz inequality gives $Z_L(h)^2 \le Z_L(h^+)\,Z_L(h^-)$, where $h^+$ agrees with $h$ on $\mathbb{T}^+$ and with its reflection on $\mathbb{T}^-$, and $h^-$ is defined in the same way from $\mathbb{T}^-$. The function $Z_L$ is continuous, unchanged when a constant is added to $h$, and tends to $0$ as some difference $h_x - h_y$ tends to infinity, so it has a maximizer. If a maximizer is not constant, some plane through bonds meets a bond on which it is not constant, and for that plane one of $h^\pm$ is again a maximizer with fewer bonds on which it is not constant. A maximizer with the fewest such bonds is therefore constant, which gives the inequality.

## Sources

- M. Biskup, [*Reflection positivity and phase transitions in lattice spin models*](https://arxiv.org/abs/math-ph/0610025v2), arXiv:math-ph/0610025v2 (27 April 2009), §5.2, Theorem 5.6 (Gaussian domination) and its proof, pp. 41–42. The source writes the exponent as $-\beta \sum J^{(L)}_{xy} |S_x - S_y + h_x - h_y|^2$ for the couplings $J^{(L)}_{xy}$ and holds the inequality for every $\beta \ge 0$; the exponent above is the case of nearest-neighbour couplings and of the value of its inverse temperature for which $h = 0$ gives the Gibbs weight of $H_L$.
