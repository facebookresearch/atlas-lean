# Polyomino counts by symmetry

Fix a positive integer $n$. For two [polyominoes of order $n$](square-lattice-polyomino.md) $P,Q\in\mathcal P_n$, identify $P$ with $Q$ exactly when

$$
Q=\{v+g(p):p\in P\}
$$

for some $v\in\mathbb Z^2$ and one of the allowed maps $g$ below. Write $R(x,y)=(-y,x)$ for a quarter-turn and $S(x,y)=(-x,y)$ for a reflection.

- **Fixed:** $t(n)$ counts classes with only the identity allowed for $g$. This is the fixed polycube count $A_2(n)$.
- **Chiral (one-sided):** $c(n)$ counts classes with $g=R^k$ for $k\in\{0,1,2,3\}$.
- **Free:** $f(n)$ counts classes with $g=R^k$ or $g=R^k\circ S$ for $k\in\{0,1,2,3\}$.

## Depends on

- [Square-lattice polyominoes of a given order](square-lattice-polyomino.md)
- [Fixed polycubes](../../../../Combinatorics/tilings-board-placements/fixed-polycubes/fixed-polycube.md) for the representatives up to translation.
- [Number of fixed polycubes](../../../../Combinatorics/tilings-board-placements/fixed-polycubes/fixed-polycube-count.md) in dimension two.

## Proof depends on

These are definitions.

## Sources

- [The Open Problems Project, Problem 37, *Counting Polyominoes*](https://topp.openproblem.net/p37), revision of 14 December 2026, Statement (the three equivalence conventions) and Partial and Related Results (notation $t(n)$ and the term *one-sided*).
- Gill Barequet and Mira Shalah, [*Improved Upper Bounds on the Growth Constants of Polyominoes and Polycubes*](https://arxiv.org/abs/1906.11447v2), Algorithmica 84 (2022), 3559–3586; arXiv:1906.11447v2, §1, p. 1 (fixed polycubes and the notation $A_d(n)$).
