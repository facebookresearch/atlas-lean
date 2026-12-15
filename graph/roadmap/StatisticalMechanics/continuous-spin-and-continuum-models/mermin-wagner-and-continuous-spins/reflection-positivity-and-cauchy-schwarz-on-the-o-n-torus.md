# Reflection positivity and the Cauchy–Schwarz inequality on the periodic torus

For every reflection of the periodic torus in a plane that bisects bonds, the product of the single-spin measures is reflection positive, reflection-positive measures satisfy an exponential Cauchy–Schwarz inequality, and the Gibbs measure of the nearest-neighbour $O(N)$ model is reflection positive.

Let $d \ge 1$, $N \ge 1$ and let $L \ge 2$ be even. Identify $\mathbb{Z}/L\mathbb{Z}$ with $\{1, \dots, L\}$ and write $\mathbb{T} = \mathbb{T}_L^d$ for the torus of the [$O(N)$ model on the periodic torus](classical-o-n-model-on-the-periodic-torus.md). A *plane through bonds* is given by a direction $j \in \{1, \dots, d\}$ and a shift $k \in \{0, \dots, L/2 - 1\}$. Its halves of the torus are

$$
\mathbb{T}^+ = \{x : x_j \in \{k+1, \dots, k + L/2\} \bmod L\}, \qquad \mathbb{T}^- = \mathbb{T} \setminus \mathbb{T}^+,
$$

and its reflection $\vartheta : \mathbb{T} \to \mathbb{T}$ replaces $x_j$ by $2k + 1 - x_j \bmod L$ and fixes the other coordinates. It exchanges $\mathbb{T}^+$ and $\mathbb{T}^-$, and the bonds that join the two halves, those between $x_j = k$ and $x_j = k + 1$ and those between $x_j = k + L/2$ and $x_j = k + L/2 + 1$, each join a site $x \in \mathbb{T}^+$ to $\vartheta(x)$. Let $\mathcal{A}^\pm$ be the bounded measurable real functions of the spins $(S_x)_{x \in \mathbb{T}^\pm}$, and for $f \in \mathcal{A}^+$ let $\vartheta f \in \mathcal{A}^-$ be the function $S \mapsto f\big((S_{\vartheta(x)})_{x \in \mathbb{T}^+}\big)$. A probability measure $\mu$ on $(\mathbb{S}^{N-1})^{\mathbb{T}}$ is *reflection positive* with respect to $\vartheta$ if, for all $f, g \in \mathcal{A}^+$, $\mathbb{E}_\mu(f\,\vartheta g) = \mathbb{E}_\mu(g\,\vartheta f)$ and $\mathbb{E}_\mu(f\,\vartheta f) \ge 0$.

**Theorem.** For every plane through bonds, with reflection $\vartheta$:

1. The product measure $\bigotimes_{x \in \mathbb{T}} \lambda$ is reflection positive with respect to $\vartheta$.
2. (Cauchy–Schwarz inequality.) If $\mu$ is reflection positive with respect to $\vartheta$ and $A, B, C_1, \dots, C_m, D_1, \dots, D_m \in \mathcal{A}^+$, then

$$
\Big(\mathbb{E}_\mu\, e^{A + \vartheta B + \sum_{\alpha} C_\alpha\, \vartheta D_\alpha}\Big)^2
\le \mathbb{E}_\mu\, e^{A + \vartheta A + \sum_{\alpha} C_\alpha\, \vartheta C_\alpha}\ \cdot\ \mathbb{E}_\mu\, e^{B + \vartheta B + \sum_{\alpha} D_\alpha\, \vartheta D_\alpha}.
$$

3. For every $\beta > 0$ the Gibbs measure $\mu_{L,\beta}$ of the torus model is reflection positive with respect to $\vartheta$.

## Depends on

- [Classical O(N) spin model on the periodic torus](classical-o-n-model-on-the-periodic-torus.md): the torus, the single-spin measure $\lambda$ and the Gibbs measure $\mu_{L,\beta}$

## Expansion

For the first part, the sets $\mathbb{T}^+$ and $\mathbb{T}^-$ are disjoint, so $f$ and $\vartheta g$ are independent under the product measure, and $\mathbb{E}(f\,\vartheta g) = \mathbb{E}(f)\,\mathbb{E}(g)$, which gives both conditions. For the second part, the Cauchy–Schwarz inequality $\mathbb{E}_\mu(f\,\vartheta g)^2 \le \mathbb{E}_\mu(f\,\vartheta f)\,\mathbb{E}_\mu(g\,\vartheta g)$ of the positive semidefinite form $f, g \mapsto \mathbb{E}_\mu(f\,\vartheta g)$ is applied to each term of the series

$$
\mathbb{E}_\mu\, e^{A + \vartheta B + \sum_\alpha C_\alpha \vartheta D_\alpha}
= \sum_{n \ge 0} \frac{1}{n!} \sum_{\alpha_1, \dots, \alpha_n} \mathbb{E}_\mu\big[(e^{A} C_{\alpha_1} \cdots C_{\alpha_n})\, \vartheta(e^{B} D_{\alpha_1} \cdots D_{\alpha_n})\big],
$$

and once more to the resulting sum, and the result is resummed. For the third part, the Hamiltonian splits as $-H_L = A + \vartheta A + \sum_{i=1}^N \sum_{x} S_x^{i}\, \vartheta(S_x^{i})$, where $A \in \mathcal{A}^+$ is the sum of $S_x \cdot S_y$ over the bonds inside $\mathbb{T}^+$ and the last sum runs over the bonds that join the two halves, each joining $x \in \mathbb{T}^+$ to $\vartheta(x)$. Expanding the exponential of the last sum, $\mathbb{E}_{\mu_{L,\beta}}(f\,\vartheta g)$ is $Z_{L,\beta}^{-1}$ times a series with terms $\frac{\beta^n}{n!}\,\mathbb{E}_{\otimes\lambda}\big(F\,\vartheta G\big)$, $F = f e^{\beta A} S_{x_1}^{i_1} \cdots S_{x_n}^{i_n}$ and $G = g e^{\beta A} S_{x_1}^{i_1} \cdots S_{x_n}^{i_n}$ in $\mathcal{A}^+$. Both conditions follow term by term from the first part; no Cauchy–Schwarz inequality is involved.

## Sources

- M. Biskup, [*Reflection positivity and phase transitions in lattice spin models*](https://arxiv.org/abs/math-ph/0610025v2), arXiv:math-ph/0610025v2 (27 April 2009), §5.1: Definition 5.1 (reflection positivity) and the setting of planes of reflection, p. 38; Lemma 5.2 (product measures), pp. 38–39; Lemma 5.3 (the Cauchy–Schwarz inequality (5.6) and its exponential form (5.7)), p. 39; Corollary 5.4 (Hamiltonians of the form $-H_L = A + \vartheta A + \sum_\alpha C_\alpha\,\vartheta C_\alpha$), p. 40; Lemma 5.5 and (5.12)–(5.13) (the nearest-neighbour decomposition, for reflections through bonds), pp. 40–41. The source treats planes through sites and through bonds; only reflections through bonds are stated here.
