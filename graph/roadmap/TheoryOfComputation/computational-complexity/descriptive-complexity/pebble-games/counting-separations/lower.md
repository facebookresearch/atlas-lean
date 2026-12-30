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
- [Consistent flips in the bijective game on complete graph companions](consistent-flips-in-the-bijective-game.md)
- [Transferring pebbles to a star in the weak bijective game](transferring-pebbles-to-an-incident-star.md)
- [Encoding vertex colors with leaves in two bijective games](encoding-vertex-colors-with-leaves.md)

## Expansion

Check the two strategies and the passage to uncolored graphs against Theorem 5.17(1)
and footnote 6. In applying the counting characterization, use ordinary play on the
uncolored graphs with $k-1$ labels, not the intermediate weak game.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3:
  §5.2, Theorem 5.17(1), p. 37, proof of part (1) and footnote 6 on p. 38.
