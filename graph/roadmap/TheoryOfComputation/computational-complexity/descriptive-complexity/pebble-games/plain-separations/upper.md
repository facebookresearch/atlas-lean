# First-order equivalence with $k$ variables is strictly finer than weak plain play

Fix an integer $k\ge 3$. On pairs of finite nonempty simple undirected graphs, first-order
equivalence without counting with at most $k$ variable names is a proper subset of weak
plain $k$-pebble equivalence:

$$
\equiv_L^k\ \subsetneq\ \equiv_L^{<k}.
$$

The relation on the left compares truth of sentences. The one on the right asks whether
player II can keep playing forever from the empty position.

## Depends on

- [Finite simple graphs](../../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Equivalence in $k$-variable first-order logic](../variable-equivalence.md)
- [Weak $k$-pebble equivalence without counting](../weak-plain-game.md)

## Proof depends on

- [First-order logic and plain play](../logical-characterizations/plain-play.md)
- [The two parity companions of a multigraph](../cfi-companions.md)
- [The threshold gadget for a companion edge](../threshold-gadget.md)
- The comparison with ordinary $k$-pebble play and the plain strategies for the second witness pair.

## Expansion

Separate the inclusion from strictness. For the latter, check the individual replies on the
companions of the graph with replaced edges. Account for the treatment of vertex colors and
for the rule governing the pair marked for removal.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3:
  §5.3, Remark 5.25 and its proof, p. 52, comparison with $k$ variables;
  §5.2, witness construction for Theorem 5.17(2), pp. 41–46.
