# Lower bound on the zero mode of the O(N) spin field on the periodic torus

The infrared bound and the unit length of the spins force the mean squared magnetization of the $O(N)$ model on an even periodic torus to be at least $1 - \frac{N}{2\beta} L^{-d} \sum_{k \ne 0} E(k)^{-1}$.

Let $d \ge 1$, $N \ge 1$, let $L \ge 2$ be even and let $\beta > 0$, and let $\mu_{L,\beta}$ be the Gibbs measure of the [$O(N)$ model on the periodic torus](classical-o-n-model-on-the-periodic-torus.md).

**Lemma (spin-wave condensation).**

1. For every even $L \ge 2$ and every $\beta > 0$,

$$
\frac{1}{|\mathbb{T}_L^d|} \sum_{x \in \mathbb{T}_L^d} \langle S_0 \cdot S_x \rangle_{L,\beta} \ \ge\ 1 - \frac{N}{2 \beta}\, \frac{1}{L^d} \sum_{k \in \mathbb{T}_L^{*d} \setminus \{0\}} \frac{1}{E(k)}.
$$

2. If $d \ge 3$, then, with $I_d$ the [integral of $1/(2E(k))$](finiteness-of-the-infrared-integral-in-d-at-least-three.md),

$$
\liminf_{\substack{L \to \infty \\ L \text{ even}}} \frac{1}{|\mathbb{T}_L^d|} \sum_{x \in \mathbb{T}_L^d} \langle S_0 \cdot S_x \rangle_{L,\beta} \ \ge\ 1 - \frac{N I_d}{\beta}.
$$

## Depends on

- [Classical O(N) spin model on the periodic torus](classical-o-n-model-on-the-periodic-torus.md): the Gibbs measure $\mu_{L,\beta}$, the dual tori and the dispersion $E(k)$
- [Finiteness of the lattice integral of 1/E(k) in dimension d ≥ 3 and convergence of its torus sums](finiteness-of-the-infrared-integral-in-d-at-least-three.md): the integral $I_d$

## Proof depends on

- [Fröhlich–Simon–Spencer infrared bound for the O(N) model on the periodic torus](infrared-bound-for-the-o-n-torus-model.md): the bound on $\langle \|\hat{S}(k)\|_2^2 \rangle$ at nonzero momenta
- [Finiteness of the lattice integral of 1/E(k) in dimension d ≥ 3 and convergence of its torus sums](finiteness-of-the-infrared-integral-in-d-at-least-three.md): convergence of the torus sums, for the second part

## Expansion

By Parseval's identity and $\|S_x\|_2 = 1$ one has $\sum_{k \in \mathbb{T}_L^{*d}} \|\hat{S}(k)\|_2^2 = |\mathbb{T}_L^d|$, and $\|\hat{S}(0)\|_2^2 = |\mathbb{T}_L^d|\,\|M\|_2^2$ for the mean spin $M = |\mathbb{T}_L^d|^{-1} \sum_x S_x$. By translation invariance of $\mu_{L,\beta}$, $\langle \|M\|_2^2 \rangle = |\mathbb{T}_L^d|^{-1} \sum_x \langle S_0 \cdot S_x \rangle$. The infrared bound gives $\sum_{k \ne 0} \langle \|\hat{S}(k)\|_2^2 \rangle \le \frac{N}{2\beta} \sum_{k \ne 0} E(k)^{-1}$, which yields the first part after division by $|\mathbb{T}_L^d|$. The second part follows because $\frac{1}{2} \cdot L^{-d} \sum_{k \ne 0} E(k)^{-1}$ tends to $I_d$.

## Sources

- M. Biskup, [*Reflection positivity and phase transitions in lattice spin models*](https://arxiv.org/abs/math-ph/0610025v2), arXiv:math-ph/0610025v2 (27 April 2009), Corollary 3.4 (spin-wave condensation) and its proof, pp. 19–20, and the discussion after it, p. 20. The source states the bound, for its inverse temperature $\beta_B$, as $\langle L^{-2d}|\sum_x S_x|^2 \rangle \ge 1 - \frac{\nu}{2\beta_B} G_L(0,0)$ with $G_L(0,0) = L^{-d} \sum_{k \ne 0} (1 - \hat{J}(k))^{-1}$; with $1 - \hat{J}(k) = E(k)/d$ one has $G_L(0,0) = d\,L^{-d} \sum_{k \ne 0} E(k)^{-1}$, and with $\beta_B = d\beta$ the bound is the first part above. Read with the factor $\frac{1}{2}$ and the sum over ordered pairs of (3.1), $\beta_B = 2 d \beta$, and the source's second term would be half of the one above; the first part above is the weaker form.
