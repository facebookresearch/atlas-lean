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

Expand the remaining first partials in (4) by the product rule, keeping the factors indexed by their labels even when two factors have the same value. For a fixed graph $D$, choose a subset $B$ of its directed cycles. Their vertices give the selected set $S$, and following their arrows gives the permutation of $S$, including each selected loop as a fixed point. For every $i$ outside $S$ other than $0$, the unique edge $i\to j$ of $D$ now prescribes the factor $h_j$ hit by $\partial/\partial x_i$. Conversely these choices reconstruct the term indexed by $D$. Thus each marking contributes once with sign $(-1)^{|B|}$. If $D$ has a cycle, toggling one fixed cycle cancels the markings in pairs. If it has none, its sole marking is empty and all successor paths terminate at $0$. An auxiliary loop at $0$ is never marked.

## Related results

- [Formal differentiation in one chosen variable](https://github.com/facebookresearch/atlas-lean/blob/c0e08ebc9eaa96bfb19756a043b127e3903606ae/graph/roadmap/RingTheory/formal-power-series/partial-derivatives-of-multivariate-power-series/first-partial-as-a-derivation.md), for the product rule used to assign the remaining derivatives to indexed factors.

## Sources

- E. A. Bender and L. B. Richmond, [*A Multivariate Lagrange Inversion Formula for Asymptotic Calculations*](https://mathweb.ucsd.edu/~ebender/reprints/99.pdf), *Electronic Journal of Combinatorics* 5 (1998), R33, §2, pp. 3–4, graph expansion following (4) and the final cancellation.
