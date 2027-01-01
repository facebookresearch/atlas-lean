# Low-temperature symmetry breaking of the classical O(N) model in dimension d ≥ 3

For $d \ge 3$ and $\beta > N I_d$, the nearest-neighbour $O(N)$ model on $\mathbb{Z}^d$ has, for every direction $\theta \in \mathbb{S}^{N-1}$, a translation-invariant ergodic Gibbs measure with spontaneous magnetization $m_*(\beta) > 0$ in the direction $\theta$; these measures are pairwise mutually singular.

Let $d \ge 3$, $N \ge 1$ and let $I_d = (2\pi)^{-d} \int_{(-\pi,\pi]^d} dk / (2E(k))$ be the [lattice integral](finiteness-of-the-infrared-integral-in-d-at-least-three.md) of the dispersion $E(k) = \sum_{j=1}^d (1 - \cos k_j)$ of the [torus model](classical-o-n-model-on-the-periodic-torus.md). For $\beta > 0$, let $\mathcal{G}_\beta$ be the set of infinite-volume Gibbs measures of the nearest-neighbour $O(N)$ model on $\mathbb{Z}^d$ at inverse temperature $\beta$, with single-spin space $\mathbb{S}^{N-1}$ and its normalized surface measure, and the pair interaction $-S_x \cdot S_y$ for $\|x - y\|_1 = 1$, as in the [free-energy theorem](ergodic-gibbs-states-from-the-free-energy-in-a-field.md). Write $\Lambda_L = \{1, \dots, L\}^d$.

**Theorem (Fröhlich–Simon–Spencer).** For every $\beta > N I_d$ there is $m_*(\beta) > 0$ such that for every $\theta \in \mathbb{S}^{N-1}$ there exists a translation-invariant ergodic $\mu_\theta \in \mathcal{G}_\beta$ with

$$
\frac{1}{|\Lambda_L|} \sum_{x \in \Lambda_L} S_x \ \longrightarrow\ m_*(\beta)\, \theta \qquad \mu_\theta\text{-almost surely as } L \to \infty.
$$

The measures $\mu_\theta$, $\theta \in \mathbb{S}^{N-1}$, are pairwise mutually singular.

## Depends on

- [Classical O(N) spin model on the periodic torus](classical-o-n-model-on-the-periodic-torus.md): the torus model whose dispersion $E(k)$ defines $I_d$
- [Finiteness of the lattice integral of 1/E(k) in dimension d ≥ 3 and convergence of its torus sums](finiteness-of-the-infrared-integral-in-d-at-least-three.md): the constant $I_d$
- [Gibbs specifications and the general DLR equation](../../ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/gibbs-specification-and-dlr-equation.md): the infinite-volume Gibbs measures $\mathcal{G}_\beta$

## Proof depends on

- [Lower bound on the zero mode of the O(N) spin field on the periodic torus](lower-bound-on-the-o-n-torus-zero-mode.md): the lower bound $1 - N I_d/\beta$ on the lower limit, as $L \to \infty$ through even values, of the mean squared magnetization of the torus measures
- [Translation-invariant ergodic Gibbs states from the free energy in a field](ergodic-gibbs-states-from-the-free-energy-in-a-field.md): ergodic Gibbs measures from the one-sided derivative of the torus free energy at zero field

## Background

- [Classical O(N) spin model on Z^d](classical-on-lattice-spin-model.md): the $O(N)$ Gibbs specification for $N \ge 2$ with general couplings and a field

## Expansion

For $g = \theta \cdot S_0$ and the total spin $M_L = \sum_{x \in \mathbb{T}_L^d} S_x$ of the torus, the lower bound on the zero mode gives $\langle L^{-2d} \|M_L\|_2^2 \rangle_{L,\beta} \ge 1 - N I_d/\beta + o(1)$. Since $\|M_L\|_2 \le L^d$, this makes $\|M_L\|_2 \ge \epsilon L^d$ with probability bounded below, for a suitable $\epsilon > 0$, and the rotation invariance of $\mu_{L,\beta}$ then gives $\theta \cdot M_L \ge \epsilon' L^d$ with probability bounded below. Hence the right derivative at zero field of the torus free energy of $\theta \cdot S_0$, which does not depend on $\theta$ by rotation invariance, is positive; call it $m_*(\beta)$. The free-energy theorem gives a translation-invariant ergodic $\mu_\theta \in \mathcal{G}_\beta$ with $\int \theta \cdot S_0 \, d\mu_\theta = m_*(\beta)$. The ergodic theorem gives the almost sure limit $v$ of the spin averages, a constant vector with $\theta \cdot v = m_*(\beta)$. An orthogonal map taking $v$ to $\|v\|_2\, \theta$ maps $\mu_\theta$ to a translation-invariant Gibbs measure whose mean of $\theta \cdot S_0$ is $\|v\|_2$, so $\|v\|_2 \le m_*(\beta)$ by the second part of the free-energy theorem. With $\theta \cdot v = m_*(\beta)$ and $\|\theta\|_2 = 1$ this gives $v = m_*(\beta)\, \theta$, and the measures for different $\theta$ are mutually singular because their spin averages converge to different vectors.

## Sources

- M. Biskup, [*Reflection positivity and phase transitions in lattice spin models*](https://arxiv.org/abs/math-ph/0610025v2), arXiv:math-ph/0610025v2 (27 April 2009), Theorem 3.5 (phase coexistence in the $O(n)$ model) and its proof, pp. 20–22, including the remark after (3.25) that the measures are mutually singular, p. 21. The source writes the threshold as $\beta_0 = \frac{n}{2} \int_{[-\pi,\pi]^d} \frac{dk}{(2\pi)^d} (1 - \hat{J}(k))^{-1}$ for its inverse temperature $\beta_B$; with $1 - \hat{J}(k) = E(k)/d$ one has $\beta_0 = d\,N I_d$, so $\beta_B > \beta_0$ reads $\beta > N I_d$ for $\beta_B = d\beta$, the threshold above, at which the lower bound $1 - N I_d/\beta$ of the zero-mode lemma is positive. Read with the factor $\frac{1}{2}$ and the sum over ordered pairs of (3.1), $\beta_B = 2 d \beta$, and the source's condition would be $\beta > N I_d/2$; the range of $\beta$ above is the smaller one.
- Biskup, §3.4, p. 24, attributes the infrared bound and its application to the phase transition of the $O(n)$ model to J. Fröhlich, B. Simon and T. Spencer, "Infrared bounds, phase transitions and continuous symmetry breaking", *Communications in Mathematical Physics* 50 (1976), 79–95, [doi:10.1007/BF01608557](https://doi.org/10.1007/BF01608557).
