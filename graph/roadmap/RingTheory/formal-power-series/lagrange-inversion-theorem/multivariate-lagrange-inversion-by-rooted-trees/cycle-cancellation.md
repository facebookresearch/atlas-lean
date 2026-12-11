# Cycle cancellation leaves only trees directed toward the root

Consider a graph on $\{0,\ldots,d\}$ in which every positive label has one outgoing edge and $0$ has none. Write $\mathcal C(D)$ for its directed cycles, including loops. In the signed expansion leading to the tree formula, the multiplier of $W(D;h)$ is

$$\sum_{B\subseteq\mathcal C(D)}(-1)^{|B|}.$$

This multiplier is zero if $D$ has any cycle and one otherwise. The surviving graphs are exactly the spanning trees oriented toward $0$: starting at any other label and following outgoing edges reaches $0$. No loop is added to $0$ when counting $\mathcal C(D)$.

## Depends on

- [Differentiation assigned to the incoming edges](incoming-edge-derivatives.md)
- [Labeled directed graph](../../../../GraphTheory/directed-graphs/labeled-directed-graphs/labeled-digraph.md)
- [Functional graphs: transient depth, cycles and canonical cycle representatives](../../../../GraphTheory/directed-graphs/functional-graphs/functional-graph-transient-depth-and-cycles.md)
- [Acyclic digraph](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs-and-topological-orders/is-acyclic.md)
- [Rooted-tree criterion](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs-and-topological-orders/is-rooted-tree-iff.md), applied after reversing the arrows to convert the toward-root convention to the outward one.

## Proof depends on

- [The cycle signs in the expansion of a determinant](partial-permutations.md)
- [Functional graphs: transient depth, cycles and canonical cycle representatives](../../../../GraphTheory/directed-graphs/functional-graphs/functional-graph-transient-depth-and-cycles.md)
- [Power set of a subset of a fixed set](../../../../SetTheory/sets-functions-relations/power-set.md)
- [Number of fixed-cardinality subsets](../../../../SetTheory/finite-sets/card-powerset-card.md), for grouping the subsets of cycles by cardinality.

## Expansion

The cycles in the chosen partial permutation are a selected subset of the disjoint cycles of $D$. Marking or unmarking one cycle pairs terms of opposite sign. Without a cycle, a finite outgoing path must terminate at the only label without a successor, namely $0$.

## Sources

- E. A. Bender and L. B. Richmond, [*A Multivariate Lagrange Inversion Formula for Asymptotic Calculations*](https://mathweb.ucsd.edu/~ebender/reprints/99.pdf), *Electronic Journal of Combinatorics* 5 (1998), R33, §2, pp. 3–4, graph expansion following (4) and the final cancellation.
