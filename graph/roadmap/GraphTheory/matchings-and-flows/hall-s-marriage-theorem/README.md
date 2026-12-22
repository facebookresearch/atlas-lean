# Hall's marriage theorem

Let $(A_i)_{i\in I}$ be a family of finite subsets of a set $X$ with decidable equality. There is an injective map $f:I\to X$ with $f(i)\in A_i$ for every $i$ if and only if, for every finite $J\subseteq I$, the union of the sets $A_i$ with $i\in J$ has at least as many elements as $J$. The index set $I$ need not be finite. When $I$ is empty the empty map works; if any $A_i$ is empty, the singleton test at $i$ fails.

## Idea

A shortage of available representatives for even one finite group of indices rules out an injection. The theorem says that these local shortages are the only obstruction, provided each individual choice set is finite.

## Statements

- [Distinct representatives of a family of finite sets](distinct-representatives-of-a-family-of-finite-s.md)

## In Mathlib

- [`SimpleGraph.exists_isMatching_of_forall_ncard_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Hall.lean#L61 "SimpleGraph.exists_isMatching_of_forall_ncard_le") gives the bipartite graph formulation: in a locally finite bipartite graph, a matching covers the first part if each subset of that part has natural cardinality at most that of its combined neighbourhood. Mathlib’s natural cardinality of an infinite set is zero here.
