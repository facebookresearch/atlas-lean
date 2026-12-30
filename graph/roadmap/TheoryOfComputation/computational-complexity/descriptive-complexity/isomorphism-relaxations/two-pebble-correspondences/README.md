# Good matrix solutions and the two-pebble games

Let $G,H$ be finite nonempty simple undirected graphs with adjacency matrices $A,B$ and
loop-free complement matrices $A^c,B^c$. The orders are not assumed equal.

**Real arithmetic.** The following three conditions are equivalent:

1. $G,H$ are fractionally isomorphic.
2. $AX=XB$ admits a good real solution $X$.
3. Player II has a winning strategy in the bijective two-pebble game on $G,H$.

**Boolean arithmetic.** The following three conditions are equivalent:

1. $G,H$ are Boolean isomorphic.
2. $AX=XB$ and $A^cX=XB^c$ admit a simultaneous good Boolean solution $X$.
3. Player II has a winning strategy in the plain two-pebble game on $G,H$.

Both games start with the board empty. Goodness requires positive entries throughout
matching partition blocks and zeros elsewhere, with the stability and matching conditions
for the indicated arithmetic.

## Idea

A bijection must match all possible choices at once. In the plain game player II answers
just one choice. The matrix conditions also distinguish counting neighbors from asking
whether a neighbor exists. The Boolean test asks the existence question for both edges
and distinct nonedges.

## Statements

- [Fractional isomorphism and the bijective two-pebble game](real.md)
- [Boolean isomorphism and the plain two-pebble game](boolean.md)
- [Back-and-forth systems for the plain two-pebble game on graphs](back-and-forth-systems-for-the-plain-two-pebble-game.md)
- [Boolean solutions of B-ISO are the indicator matrices of back-and-forth systems](boolean-solutions-and-back-and-forth-systems.md)
- [The largest back-and-forth system is a union of matched blocks](the-largest-back-and-forth-system.md)

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3:
  §2, pp. 4–5, rules of play; §4.3, Definition 4.7, Lemma 4.8 and Corollary 4.9(a)–(b), pp. 18–19.
