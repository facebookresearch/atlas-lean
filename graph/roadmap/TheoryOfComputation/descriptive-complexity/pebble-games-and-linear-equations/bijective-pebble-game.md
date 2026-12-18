# The bijective pebble game

Fix $k\ge1$ and two finite structures $A,B$ of the same relational signature. Start with $k$ labeled pairs of pebbles off the board. Spoiler names a label; lift that pair if it is on the board. Before knowing which element Spoiler will choose, Duplicator names a bijection $f:A\to B$. If none exists, Duplicator loses. Spoiler then places the chosen pebble on any $a\in A$; its partner goes on $f(a)$ in $B$. All other pairs stay in place.

Duplicator wins by keeping the pairs on the board a local isomorphism after every round, however long play continues.

## Depends on

- [Local isomorphisms of pebbled positions](local-isomorphism.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, “Pebble games and linear equations”, *Journal of Symbolic Logic* **80** (2015), 797–844 ([published paper](https://doi.org/10.1017/jsl.2015.28)); [arXiv v3](https://arxiv.org/abs/1204.1990v3), §2, before Theorem 2.2.
- S. Abramsky, A. Dawar and P. Wang, “The Pebbling Comonad in Finite Model Theory”, LICS 2017, §5.1, Theorem 16 ([author version](https://arxiv.org/abs/1704.05124v1)).
