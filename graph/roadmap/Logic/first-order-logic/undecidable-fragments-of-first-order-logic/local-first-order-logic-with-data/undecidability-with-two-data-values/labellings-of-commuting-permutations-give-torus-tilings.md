# Labellings of commuting permutations give torus tilings

Let $\mathcal D = (D, D_H, D_V)$ be a [domino system](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md). Let $X$ be a nonempty set, let $h$ and $v$ be permutations of $X$ with $h \circ v = v \circ h$, and let $t \colon X \to D$ be a map with

$$
(t(p), t(h(p))) \in D_H \qquad\text{and}\qquad (t(p), t(v(p))) \in D_V \qquad\text{for every } p \in X .
$$

1. If $m \ge 1$ is an integer with $h^m = v^m = \mathrm{id}$, then for every $p_0 \in X$ the map $(i, j) \mapsto t(h^i v^j(p_0))$, for $0 \le i, j < m$, is a tiling of the torus $\mathbb Z_m \times \mathbb Z_m$ by $\mathcal D$.
2. If $X$ is finite, such an $m$ exists. So $\mathcal D$ tiles some square torus.

The points $h^i v^j(p_0)$ need not be distinct, and they need not exhaust $X$.

## Depends on

- [Domino systems on square tori](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md)

## Proof depends on

- [Number of permutations of a finite type](../../../../../Combinatorics/permutations/card-perm.md), for part 2: a finite set has finitely many permutations

## Expansion

The statement and its proof are derived here. A good expansion treats the tiling for a given $m$ and the existence of $m$ separately. A published account of this passage from commuting permutations to torus tilings would settle the page.

## Related topics

- [Tilings of a square torus are labellings of its two shifts](tilings-of-a-square-torus-label-its-two-shifts.md), the converse passage

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997, Definition 3.1.2, p. 89, as cited on the page on [domino systems on square tori](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md), for domino systems and their tilings. The statement for commuting permutations is derived here.
