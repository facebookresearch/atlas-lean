# Disjoint infinite valid paths of the tile set SNAKES in one tiling

Take the [tile set SNAKES](../../../undecidable-problems/wang-tiles/the-tile-set-snakes.md), and let $c$ be a tiling of the plane by SNAKES, valid or not. An *infinite valid path* of $c$ is a family $(p_i)_{i\in I}$ of cells, with $I$ the set of the integers $i\ge0$ or the set of the integers $i\le0$, such that $c$ is valid at every $p_i$ with $i\in I$ and the arrow of the tile at $p_i$ points to $p_{i+1}$ for all $i$ with $i\in I$ and $i+1\in I$. So for the integers $i\le0$ the path has a last cell $p_0$, and nothing is asked of its arrow.

**Goal.** Show that there is an integer $r\ge1$, which does not depend on $c$, such that any family of pairwise disjoint infinite valid paths of $c$ has at most $r$ members.

This bound is not established here. Pages that use it state their results under the assumption that it holds.

## Depends on

- [The tile set SNAKES and its plane-filling property](../../../undecidable-problems/wang-tiles/the-tile-set-snakes.md)

## Proof depends on

None.

## Expansion

- Source check first: say which form of the bound the first article below proves, for which tile set, whether the tiling may be invalid at other cells, and whether it covers the paths that are infinite only backwards; give the exact place. After it the goal can be stated as a result or has to be changed.
- A good expansion states the nested $2^n\times2^n$ blocks along which the paths of SNAKES follow the Hilbert curve. A long valid path fills one of the blocks near its start and one near its end, and only a bounded number of blocks of one size fit near a given cell.

## Sources

- T. Meyerovitch, *Finite entropy for multidimensional cellular automata*, Ergodic Theory and Dynamical Systems 28 (2008), 1243–1260, as the expected source of such a bound; the form and the place are not checked.
- J. Jalonen and J. Kari, *On the conjugacy problem of cellular automata*, Information and Computation 274 (2020), article 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531); in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1), Section 5.1, pp. 14–17: background, for the use of this bound (p. 14).
