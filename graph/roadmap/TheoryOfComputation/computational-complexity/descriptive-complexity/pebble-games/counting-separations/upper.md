# Counting logic with $k$ variables distinguishes graphs that agree in weak bijective play

For every integer $k\ge 3$ there are finite nonempty simple undirected graphs $G,H$ such that

$$
G\equiv_C^{<k}H\qquad\text{and}\qquad G\not\equiv_C^k H.
$$

Player II has a winning strategy from the empty position in the weak bijective $k$-pebble game,
but a counting sentence with at most $k$ variable names distinguishes the graphs.

## Depends on

- [Finite simple graphs](../../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Weak bijective $k$-pebble equivalence](../weak-bijective-game.md)
- [Equivalence in $k$-variable counting logic](../counting-equivalence.md)

## Proof depends on

- [Counting logic and bijective play](../logical-characterizations/bijective-play.md)
- [The two parity companions of a multigraph](../cfi-companions.md)
- [The threshold gadget for a companion edge](../threshold-gadget.md)
- The two strategy claims of Lemma 5.18, the strategies on the modified graph and elimination of vertex colors.

## Expansion

Separate the two local strategy claims about the gadget from the strategies on the companions
after every edge of the complete graph is replaced. Account for the passage from colored to
ordinary graphs.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3:
  §5.2, Theorem 5.17(2), p. 37, footnote 6 on p. 38, Figure 1 and Lemma 5.18, pp. 41–43,
  and the proof of part (2), pp. 41–46.
