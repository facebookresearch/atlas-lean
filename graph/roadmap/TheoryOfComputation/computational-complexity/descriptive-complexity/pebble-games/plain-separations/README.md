# Both gaps around weak plain equivalence

For each integer $k\ge 3$, on finite nonempty simple undirected graphs, the following
relations occur in strictly increasing order of distinguishing power:

$$
\equiv_L^{k-1},\qquad \equiv_L^{<k},\qquad \equiv_L^k.
$$

That is, each relation after the first is a proper subset of the preceding relation on graph
pairs. The outer two compare first-order sentences without counting, using at most $k-1$ and
$k$ variable names respectively. The middle one asks whether II can play the weak plain
$k$-pebble game forever.

## Idea

A round of weak plain play calls for one reply, not a bijection. At a full board the players
must consider adjacency to the pair about to leave as well as the position that will remain.
The two gaps compare this rule to the two neighboring variable bounds without counting.

## Statements

- [Weak plain play is strictly finer than $(k-1)$-variable equivalence](lower.md)
- [First-order equivalence with $k$ variables is strictly finer than weak plain play](upper.md)

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3:
  §5.3, rules of the weak game on p. 48 and Remark 5.25 on p. 52.
