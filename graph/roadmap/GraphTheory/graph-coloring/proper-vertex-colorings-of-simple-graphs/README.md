# Proper vertex colorings of simple graphs

For a simple graph $G$ and a set of colors $C$, a proper vertex coloring is a graph homomorphism from $G$ to the complete simple graph on $C$. Equivalently, it assigns a color to each vertex so that adjacent vertices have different colors. It need not use every color. The empty graph on no vertices admits the empty assignment even if $C$ is empty; a nonempty vertex set cannot be colored from an empty palette.

## Idea

Each nonempty color class is an independent set. Conversely, a partition into independent sets gives a coloring by using the parts themselves as colors. Changing the labels of the colors does not change this partition.

## Statements

- [A coloring as a homomorphism to a complete graph](a-coloring-as-a-homomorphism-to-a-complete-graph.md)

## In Mathlib

- [`SimpleGraph.pathGraph.bicoloring`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Coloring/Constructions.lean#L30 "SimpleGraph.pathGraph.bicoloring") constructs a two-coloring of the path on $n$ vertices by parity, including the empty path.
- [`SimpleGraph.Partition.toColoring`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Partition.lean#L106 "SimpleGraph.Partition.toColoring") colors each vertex by its unique part in a partition into independent sets.
