# The counting (bijective) $k$-pebble game

Let $k\ge 1$ be an integer. Use $k$ labeled pairs of pebbles on two finite structures of the
same relational signature with nonempty domains $A,B$. Start with no pebbles placed, or with
matching labels on two specified tuples of equal length at most $k$.

1. Player I names a label. Both players lift the pebbles of this label if placed.
2. Player II announces a bijection $f:A\to B$. If the domains have different sizes, II loses immediately.
3. Knowing $f$, player I chooses $a\in A$. The two pebbles go on $a$ and $f(a)$, respectively.

Player II wins if the pairs on the board always form a local isomorphism: they must match
elements injectively and preserve and reflect every relation. The bijection may change each
round, but II must choose it before learning $a$.

## Depends on

- [The plain $k$-pebble game](plain-game.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §2, pp. 4–5, local isomorphism and rules immediately before Theorem 2.2, with tuple starts immediately after it.
