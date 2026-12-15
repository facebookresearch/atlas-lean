# Reflection positivity of the O(N) Gibbs measure on the periodic torus

For every reflection of the periodic torus in a plane that bisects bonds, the Gibbs measure of the nearest-neighbour $O(N)$ model is reflection positive.

Let $d \ge 1$, $N \ge 1$, let $L \ge 2$ be even, let $\beta > 0$, and let $\mu_{L,\beta}$ be the Gibbs measure of the [$O(N)$ model on the periodic torus](classical-o-n-model-on-the-periodic-torus.md). Identify $\mathbb{Z}/L\mathbb{Z}$ with $\{1, \dots, L\}$ and fix a coordinate direction $j \in \{1, \dots, d\}$. Let

$$
\mathbb{T}^+ = \{x : 1 \le x_j \le L/2\}, \qquad \mathbb{T}^- = \{x : L/2 < x_j \le L\},
$$

and let $\vartheta$ be the reflection of the torus that replaces $x_j$ by $L + 1 - x_j$ and fixes the other coordinates. It exchanges $\mathbb{T}^+$ and $\mathbb{T}^-$, and the bonds that join the two halves, those between $x_j = L/2$ and $x_j = L/2 + 1$ and those between $x_j = L$ and $x_j = 1$, each join a site $x \in \mathbb{T}^+$ to $\vartheta(x)$. Let $\mathcal{A}^\pm$ be the bounded measurable real functions of the spins $(S_x)_{x \in \mathbb{T}^\pm}$, and for $f \in \mathcal{A}^+$ let $\vartheta f \in \mathcal{A}^-$ be the function $S \mapsto f\big((S_{\vartheta(x)})_{x \in \mathbb{T}^+}\big)$.

**Theorem (reflection positivity).** For all $f, g \in \mathcal{A}^+$:

1. $\langle f \,\vartheta g \rangle_{L,\beta} = \langle g \,\vartheta f \rangle_{L,\beta}$;
2. $\langle f \,\vartheta f \rangle_{L,\beta} \ge 0$.

## Depends on

- [Classical O(N) spin model on the periodic torus](classical-o-n-model-on-the-periodic-torus.md): the torus Gibbs measure $\mu_{L,\beta}$

## Expansion

The Hamiltonian splits as $-H_L = A + \vartheta A + \sum_{i=1}^N \sum_{\{x, \vartheta(x)\}} S_x^{i} S_{\vartheta(x)}^{i}$, where $A \in \mathcal{A}^+$ is the sum of $S_x \cdot S_y$ over the bonds inside $\mathbb{T}^+$, $\vartheta A$ is the corresponding sum over the bonds inside $\mathbb{T}^-$, and the last sum runs over the bonds that join the two halves, each of the form $C\,\vartheta C$ with $C = S_x^i \in \mathcal{A}^+$. The product of the single-spin measures is reflection positive because $f$ and $\vartheta g$ are independent under it. Expanding the exponential of the cross terms in a power series and applying the Cauchy–Schwarz inequality for the reflection-positive form $f, g \mapsto \langle f\,\vartheta g\rangle$ term by term gives the statement.

## Sources

- M. Biskup, [*Reflection positivity and phase transitions in lattice spin models*](https://arxiv.org/abs/math-ph/0610025v2), arXiv:math-ph/0610025v2 (27 April 2009), §5.1: Definition 5.1 (reflection positivity), p. 38; Lemma 5.2 (product measures), pp. 38–39; Lemma 5.3 (the Cauchy–Schwarz inequality), p. 39; Corollary 5.4 (Hamiltonians of the form $-H_L = A + \vartheta A + \sum_\alpha C_\alpha\,\vartheta C_\alpha$), p. 40; Lemma 5.5 and (5.12)–(5.13) (the nearest-neighbour decomposition, for reflections through bonds), pp. 40–41.
