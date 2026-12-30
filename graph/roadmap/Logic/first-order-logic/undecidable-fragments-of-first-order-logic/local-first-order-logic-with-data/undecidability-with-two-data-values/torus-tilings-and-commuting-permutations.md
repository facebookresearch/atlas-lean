# Tilings of square tori and commuting permutations

Let $\mathcal D = (D, D_H, D_V)$ be a [domino system](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md). The following are equivalent:

1. there is an integer $m \ge 1$ such that $\mathcal D$ tiles the torus $\mathbb Z_m \times \mathbb Z_m$;
2. there are a finite nonempty set $X$, two permutations $h$ and $v$ of $X$ with $h \circ v = v \circ h$, and a map $t \colon X \to D$ with $(t(p), t(h(p))) \in D_H$ and $(t(p), t(v(p))) \in D_V$ for every $p \in X$.

## Depends on

- [Domino systems on square tori](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md)

## Expansion

A good expansion gives the two directions separately: the torus with its two shifts, and the map $(i, j) \mapsto t(h^i v^j(p_0))$ for a fixed $p_0 \in X$.

## Sources

- ATLAS, [Domino systems on square tori](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md), for the definitions only. The equivalence is derived here.
