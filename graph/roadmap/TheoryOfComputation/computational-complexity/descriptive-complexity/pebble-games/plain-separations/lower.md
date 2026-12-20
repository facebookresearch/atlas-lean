# Weak plain play is strictly finer than $(k-1)$-variable equivalence

Fix an integer $k\ge 3$. On pairs of finite nonempty simple undirected graphs, weak plain
$k$-pebble equivalence is a proper subset of first-order equivalence without counting with
at most $k-1$ variable names:

$$
\equiv_L^{<k}\ \subsetneq\ \equiv_L^{k-1}.
$$

The relation on the left asks whether player II can keep playing forever from the empty
position. The one on the right compares truth of sentences.

## Depends on

- [Finite simple graphs](../../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Equivalence in $k$-variable first-order logic](../variable-equivalence.md)
- [Weak $k$-pebble equivalence without counting](../weak-plain-game.md)

## Proof depends on

- [First-order logic and plain play](../logical-characterizations/plain-play.md)
- [The two parity companions of a multigraph](../cfi-companions.md)
- The comparison with ordinary $(k-1)$-pebble play and the plain strategies for the first witness pair.

## Expansion

Separate the inclusion from strictness. For the latter, check the strategies on the companions
of the complete graph on $k$ vertices with individual replies rather than bijections, including
the treatment of vertex colors.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3:
  §5.3, Remark 5.25 and its proof, p. 52, comparison with $k-1$ variables;
  §5.2, witness construction for Theorem 5.17(1), pp. 37–41.
