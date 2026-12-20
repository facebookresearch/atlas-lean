# The periodized Gaussian of a positive definite matrix

Let $g$ be a natural number and $Y$ a real positive definite $g \times g$ matrix (in particular symmetric), with the norm
$\lVert x \rVert_Y = \sqrt{{}^t x Y x}$ on $\mathbb{R}^g$. For real $t$ and $x \in \mathbb{R}^g$ put

$$f_Y(t; x) = \sqrt{\det(Y)} \sum_{m \in \mathbb{Z}^g} \exp\bigl(-\pi t \lVert x - m
\rVert_Y^2\bigr),$$

the sum being taken as $0$ where the series does not converge. It is meant for $t > 0$, where the series converges.

## Remarks

Autissier (Section 2) takes an integer $g \ge 1$ and a real symmetric positive definite $g \times g$ matrix $Y$, with the norm $\lVert \cdot \rVert_Y$, and puts $f_Y(t; x)$ as above for every $(t; x) \in \mathbb{R}_+^* \times \mathbb{R}^g$. For $t > 0$ the series converges, and $f_Y(t; \cdot)$ is a positive $\mathbb{Z}^g$-periodic function. For $b \in \mathbb{R}^g$, the series $\sum_{n \in \mathbb{Z}^g} \exp\bigl(-\pi\, {}^t(n + b) Y (n + b)\bigr) = f_Y(1; -b) /
\sqrt{\det Y}$ is the right side of [a theta series majorant](../../../AlgebraicGeometry/algebraic-curves/javanpeykar-s-bound-for-belyi-curves/arakelov-invariants/exp-mul-norm-riemann-theta-le.md).

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: the definition of $f_Y$, p. 3. The published version,
  Math. Z. 273 (2013), 355–361, <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
