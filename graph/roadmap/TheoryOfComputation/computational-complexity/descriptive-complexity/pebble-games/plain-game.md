# The plain $k$-pebble game

Fix an integer $k\ge 1$ and two finite relational structures $\mathcal A,\mathcal B$ of the
same signature, with nonempty domains $A,B$. Each player has one pebble of each label
$1,\ldots,k$. Initially all are off the board.

In a round, player I chooses a label and puts that pebble on an element of either structure.
Player II puts the matching pebble on an element of the other structure. Reusing a label moves
its two pebbles; the other labels stay put.

Read the occupied labels as pairs in $A\times B$, with the $A$-element first, regardless of who
chose it. The set $p$ of these pairs must be a **local isomorphism**: it is the graph of an
injective partial map $f:A\rightharpoonup B$, and for each relation symbol $R$ of arity $r$
and all $a_1,\ldots,a_r$ in its domain,

$$
(a_1,\ldots,a_r)\in R^{\mathcal A}\quad\Longleftrightarrow\quad
(f(a_1),\ldots,f(a_r))\in R^{\mathcal B}.
$$

Player II wins if every position is a local isomorphism, even in an infinite play. A winning
strategy must ensure that outcome against every choice by I. For a start with corresponding
tuples of equal length at most $k$, place the matching labels on those entries before play.

## Depends on

- [Finite relational structures](../../../np-completeness/satisfiability/constraint-satisfaction-problems/finite-domain-csp-dichotomy/finite-templates-and-csp-of-a.md)

## Proof depends on

None.

## Related topics

- [Partial isomorphisms for one binary relation](../../../../Logic/model-theory/ehrenfeucht-fra-ss-games-on-finite-binary-relati/partial-iso.md)
- [The game with a bound on rounds instead of reusable labels](../finite-model-theory/ehrenfeuchtfraisse-theorem.md)

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §2, p. 4, rules before Theorem 2.1 and tuple starts after it.
