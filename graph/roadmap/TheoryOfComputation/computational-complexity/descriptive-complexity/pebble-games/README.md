# Pebble games

How much can two players compare while keeping only a bounded number of pairs on the board?
In the plain game, player II sees the chosen element before replying. In the counting game,
player II must first commit to a bijection. Both games use the same local-isomorphism test on
[finite relational structures](../../../np-completeness/satisfiability/constraint-satisfaction-problems/finite-domain-csp-dichotomy/finite-templates-and-csp-of-a.md).

## Rules of play

- [The plain $k$-pebble game](plain-game.md)
- [The counting (bijective) $k$-pebble game](bijective-game.md)
- [Weak bijective $k$-pebble equivalence](weak-bijective-game.md)
- [Weak $k$-pebble equivalence without counting](weak-plain-game.md)

## Variables and refinement

- [Equivalence in $k$-variable first-order logic](variable-equivalence.md)
- [Equivalence in $k$-variable counting logic](counting-equivalence.md)
- [Coordinatewise $k$-dimensional Weisfeiler–Leman refinement](coordinate-refinement.md)
- [Finite-variable logic, pebble games and refinement](logical-characterizations/README.md)

## Comparisons and strictness

- [Where weak bijective equivalence lies](counting-interleaving.md)
- [The two parity companions of a multigraph](cfi-companions.md)
- [The threshold gadget for a companion edge](threshold-gadget.md)
- [Both gaps around weak bijective equivalence](counting-separations/README.md)
- [Both gaps around weak plain equivalence](plain-separations/README.md)

## From games to the Sherali–Adams hierarchy

The [isomorphism relaxations](../isomorphism-relaxations/README.md) compare games on finite
simple undirected graphs with systems of equations. Start with
[vertex color refinement and fractional isomorphism](../isomorphism-relaxations/fractional-graph-isomorphism-from-stable-vertex-counts.md)
and the [two-pebble correspondences](../isomorphism-relaxations/two-pebble-correspondences/README.md).

For $k\ge 2$, the [Sherali–Adams level $k-1$](../isomorphism-relaxations/real-levels.md)
stops both continuity and compatibility at $k-1$. In the
[corresponding game](../isomorphism-relaxations/weak-counting-level.md), player II learns which
pair is marked for removal before choosing the bijection. The
[intermediate level](../isomorphism-relaxations/real-half-levels.md) adds continuity at level
$k$ but not compatibility at that level. See its
[counting-logic characterization](../isomorphism-relaxations/counting-half-level.md).

For the comparison without counting, see the
[intermediate Boolean system](../isomorphism-relaxations/plain-half-level.md) and the
[integer Boolean comparison](../isomorphism-relaxations/weak-plain-level.md), including the
move condition for the weak game.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §1, pp. 2–3
  and footnote 1; §2, pp. 4–6; §4, Theorems 4.3 and 4.6 and Corollary 4.9; §5.1, systems on
  pp. 21–23 and Definition 5.12; §5, Theorems 5.9, 5.16, 5.17, 5.20 and 5.21 and Remark 5.25.
