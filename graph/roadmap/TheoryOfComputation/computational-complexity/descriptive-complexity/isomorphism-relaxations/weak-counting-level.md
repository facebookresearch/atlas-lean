# Real feasibility at level $k-1$ and weak bijective play

For every integer $k\ge 2$ and finite nonempty simple undirected graphs $G,H$,

$$
 \mathrm{ISO}(k-1)\text{ for }G,H\text{ has a real solution}
 \quad\Longleftrightarrow\quad G\equiv_C^{<k} H.
$$

On the left all variables must be nonnegative. On the right player II must be able to play
forever from the empty position in the weak bijective $k$-pebble game, learning which pair
is marked for removal before choosing the bijection.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Sherali–Adams levels for graph isomorphism](real-levels.md)
- [Weak bijective $k$-pebble equivalence](../pebble-games/weak-bijective-game.md)

## Proof depends on

- [Positive real entries give winning weak bijective positions](positive-position.md)
- [Where weak bijective equivalence lies](../pebble-games/counting-interleaving.md)
- [Fractional isomorphism and two-variable counting logic](fractional-counting.md)
- The extension counts for weak game classes and the verification of the assignment by class sizes.

## Expansion

Treat the two-pebble case separately. For higher levels split the reverse implication
into the one-round class counts in (10), the assignment in (11) and the two-round counts
in (12) used for compatibility.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §5.1.2, Theorem 5.16 and proof, pp. 35–36, equations (10)–(12) on pp. 34–35; Observation 5.13, p. 32; §4.1, Theorem 4.3, p. 15.
