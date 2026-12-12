# The analytical upper bound for recursive Büchi games

On presentations of recursive Büchi games, the predicate “player 0 has a winning strategy from the initial vertex” is expressible both by a lightface $\Sigma^1_2$ formula and by a lightface $\Pi^1_2$ formula. Thus the winner problem lies in $\Sigma^1_2\cap\Pi^1_2$; this is an upper bound, not a completeness assertion.

## Proof sketch

For the first formula, there exists a strategy for player 0 such that every maximal play consistent with it is won by player 0. On an infinite play this last condition says that for every $n$ there is an $m\ge n$ with $v_m\in F$, where $F$ is the Büchi set. On a finite maximal play it says that player 1 is stuck. These tests on a coded play are arithmetical. By Borel determinacy, player 0 wins exactly when player 1 has no winning strategy. Negating the corresponding existential strategy formula for player 1 gives the other quantifier order.

## Depends on

- [The recursive Büchi winner problem](recursive-buchi-winner.md)
- [Analytical hierarchy](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Proof depends on

- [Martin's Borel determinacy theorem](../../../../SetTheory/determinacy/borel-and-analytic-determinacy/determined-of-measurable-set-borel.md)

## Sources

- M. Hutagalung, N. Hundeshagen, D. Kuske, M. Lange and É. Lozes, [“Multi-Buffer Simulations for Trace Language Inclusion”](https://doi.org/10.4204/EPTCS.226.15), *EPTCS* **226** (2016), §4, p. 218, the paragraph immediately before Theorem 6; it cites D. A. Martin, [“Borel determinacy”](https://doi.org/10.2307/1971035), *Annals of Mathematics* **102** (1975), 363–371.
