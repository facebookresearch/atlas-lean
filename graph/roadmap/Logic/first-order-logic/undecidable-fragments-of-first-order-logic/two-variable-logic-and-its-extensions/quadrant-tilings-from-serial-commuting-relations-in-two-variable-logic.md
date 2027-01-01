# Quadrant tilings from serial commuting relations in two-variable logic

Let $T$ be a finite set of tile types and let $E,N\subseteq T\times T$ be the allowed rightward
and upward pairs of an [unseeded quadrant tiling instance](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md).
There is an algorithm that takes these finite tables to two sentences $\theta$ and $\tau$ of
two-variable logic with [deterministic and ordinary transitive closure](two-step-commuting-squares-from-parity-restricted-closures.md),
respectively, such that the following are equivalent:

1. There is a map $f:\mathbb N^2\to T$ with $(f(i,j),f(i+1,j))\in E$ and $(f(i,j),f(i,j+1))\in N$ for all $i,j\in\mathbb N$.
2. The $\mathrm{FO}^2(\mathrm{DTC})$ sentence $\theta$ is satisfiable.
3. The $\mathrm{FO}^2(\mathrm{TC})$ sentence $\tau$ is satisfiable.

The models have nonempty domains and need not be finite. The only binary symbols are $H,V$.
The unary symbols are the four parity colors and one predicate per tile type. Both sentences
require exactly one color and exactly one tile at each point, an outgoing edge of each kind,
and the corresponding allowed tile pair on every edge. If $T$ is empty, both sentences are
unsatisfiable.

The deterministic sentence requires $H,V$ to be commuting total functions. The ordinary
sentence requires only equality of the endpoint sets for the two orders of taking a horizontal
and a vertical step. Both use the parity changes and square tests of the closure lemma. All
closure bodies are quantifier-free, and the tests compare only different elements. Either
convention on paths of length zero gives the same equivalence.

## Depends on

- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Two-variable logic and its counting extension](two-variable-logic-and-its-counting-extension.md), for ordinary satisfiability without counting
- [Two-step commuting squares from parity-restricted closures](two-step-commuting-squares-from-parity-restricted-closures.md), for the two operators and the square tests

## Proof depends on

- [Grid tilings from square completion](../guarded-and-fluted-fragments/grid-tilings-from-square-completion.md), for pulling labels back along a grid map in the functional case
- [König’s lemma](../../../proof-theory/reverse-mathematics-and-the-big-five/konig.md), for a branch of compatible finite tile patterns in the relational case

## Expansion

Separate the finite sentence construction, iteration of the commuting functions and the
row-by-row construction of finite squares for commuting relations. Compare the sentences
with those of Grädel, Otto and Rosen and locate their undecidability theorem.

## Sources

- E. Grädel, M. Otto and E. Rosen, "Undecidability results on two-variable logics", *Archive for Mathematical Logic* 38(4–5):313–354, 1999, doi:10.1007/s001530050130 (not read; unverified), for the undecidability that the sentences prove.
- The sentences and the equivalence are derived here.
