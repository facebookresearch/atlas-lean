# Weak bijective play distinguishes graphs that agree in $C^{k-1}$

For every integer $k\ge 3$ there are finite nonempty simple undirected graphs $G,H$ such that

$$
G\equiv_C^{k-1}H\qquad\text{and}\qquad G\not\equiv_C^{<k}H.
$$

The graphs agree on all counting sentences using at most $k-1$ variable names, but player II
has no winning strategy from the empty position in the weak bijective $k$-pebble game.

## Depends on

- [Finite simple graphs](../../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Equivalence in $k$-variable counting logic](../counting-equivalence.md)
- [Weak bijective $k$-pebble equivalence](../weak-bijective-game.md)

## Proof depends on

- [Counting logic and bijective play](../logical-characterizations/bijective-play.md)
- [The two parity companions of a multigraph](../cfi-companions.md)
- The strategies on the companions of the complete graph and the elimination of vertex colors.

## Expansion

For the companions of the complete graph on $k$ vertices, separate player II's strategy with
$k-1$ pairs in the bijective game from player I's strategy in the weak game with $k$ pairs.
Account for the passage from colored to ordinary graphs.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3:
  §5.2, Theorem 5.17(1), p. 37, proof of part (1) and footnote 6 on p. 38.
