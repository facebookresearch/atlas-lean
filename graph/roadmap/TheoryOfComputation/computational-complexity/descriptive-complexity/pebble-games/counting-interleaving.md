# Where weak bijective equivalence lies

For finite nonempty simple undirected graphs $G,H$, winning the weak bijective two-pebble
game as player II is equivalent to agreement on all two-variable counting sentences:

$$
G\equiv_C^{<2}H\quad\Longleftrightarrow\quad G\equiv_C^2 H.
$$

For every integer $k\ge 3$ the implications are

$$
G\equiv_C^k H\quad\Longrightarrow\quad G\equiv_C^{<k}H
\quad\Longrightarrow\quad G\equiv_C^{k-1} H.
$$

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Equivalence in $k$-variable counting logic](counting-equivalence.md)
- [Weak bijective $k$-pebble equivalence](weak-bijective-game.md)

## Proof depends on

- [The counting (bijective) $k$-pebble game](bijective-game.md)
- [Counting logic and bijective play](logical-characterizations/bijective-play.md)

## Expansion

Source the game characterization independently. Compare the test on the enlarged position
with the test after removal, keeping track of when II learns which pair I will discard.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §5.1.2, p. 32, comparison of the two move orders and Observation 5.13; §5.2, p. 37, alternative round order.
