# Square-lattice polyominoes of a given order

For a positive integer $n$, let $\mathcal P_n$ be the set of all polyominoes of order $n$ in the square lattice, with their positions retained. Represent each axis-aligned unit square by its center in $\mathbb Z^2$. An element of $\mathcal P_n$ is a set of $n$ such cells in which any two cells can be joined by a sequence of cells of the set, each sharing a full edge with the next.

A step changes one coordinate by $1$ or $-1$ and leaves the other unchanged. Contact at a corner does not count as a step. Holes are allowed.

## Depends on

- [Face adjacency of lattice cells](../../../../Combinatorics/tilings-board-placements/fixed-polycubes/face-adjacent.md) in dimension two.
- [Polycubes](../../../../Combinatorics/tilings-board-placements/fixed-polycubes/is-polycube-cells.md) with $n$ cells in dimension two, without a canonical position requirement.

## Proof depends on

This is a definition.

## Sources

- [The Open Problems Project, Problem 37, *Counting Polyominoes*](https://topp.openproblem.net/p37), revision of 14 December 2026, Statement (order and edge connectivity).
- Gill Barequet and Mira Shalah, [*Improved Upper Bounds on the Growth Constants of Polyominoes and Polycubes*](https://arxiv.org/abs/1906.11447v2), Algorithmica 84 (2022), 3559–3586; arXiv:1906.11447v2, §1, p. 1 (polyominoes and polycubes), and §2, p. 2 (cell centers).
