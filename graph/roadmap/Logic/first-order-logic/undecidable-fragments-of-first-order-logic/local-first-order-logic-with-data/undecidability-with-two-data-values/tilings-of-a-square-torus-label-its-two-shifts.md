# Tilings of a square torus are labellings of its two shifts

Let $\mathcal D = (D, D_H, D_V)$ be a [domino system](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md), let $m \ge 1$, and let $X = \mathbb Z_m \times \mathbb Z_m$. The horizontal and the vertical shift of $X$ are

$$
h(i, j) = (i + 1, j) \qquad\text{and}\qquad v(i, j) = (i, j + 1),
$$

with the sums taken modulo $m$. They are permutations of the finite nonempty set $X$ with $h \circ v = v \circ h$ and $h^m = v^m = \mathrm{id}$.

A map $t \colon X \to D$ is a tiling of the torus $\mathbb Z_m \times \mathbb Z_m$ by $\mathcal D$ if and only if $(t(p), t(h(p))) \in D_H$ and $(t(p), t(v(p))) \in D_V$ for every $p \in X$.

## Depends on

- [Domino systems on square tori](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here. For $m = 1$ both shifts are the identity. A published account of torus tilings through the two shifts would settle the page.

## Related topics

- [Labellings of commuting permutations give torus tilings](labellings-of-commuting-permutations-give-torus-tilings.md), the converse passage

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997, Definition 3.1.2, p. 89, as cited on the page on [domino systems on square tori](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md), for domino systems and their tilings. The statement in terms of the shifts is derived here.
