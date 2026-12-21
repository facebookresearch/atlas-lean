# The degree-sum formula

For a simple graph on a finite vertex type with decidable adjacency, the sum of all vertex degrees equals twice the number of edges.

## Idea

Count vertex–edge incidences: grouping by vertex gives its degree, while grouping by edge gives its two endpoints.

## Statements

- [Twice the number of edges](twice-the-number-of-edges.md) (`SimpleGraph.sum_degrees_eq_twice_card_edges`)

## In Mathlib

- [Enumerating the edges that appear on the right side (`SimpleGraph.edgeFinset`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Finite.lean#L58 "SimpleGraph.edgeFinset").
