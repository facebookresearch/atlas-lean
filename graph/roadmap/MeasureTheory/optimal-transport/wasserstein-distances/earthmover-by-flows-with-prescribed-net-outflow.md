# Earthmover distance as a minimum-cost flow

Let $V$ be a finite set with a metric $d$, and let $S$ and $T$ be probability distributions on $V$. The $d$-earthmover distance
between $S$ and $T$ is the minimum of $\sum_{x, y \in V} h(x, y) \, d(x, y)$ over the couplings $h$ of $S$ and $T$, the functions
$h : V \times V \to [0, \infty)$ with $\sum_{y \in V} h(x, y) = S(x)$ and $\sum_{y \in V} h(y, x) = T(x)$ for every $x \in V$. It
equals the minimum of $\sum_{x, y \in V} f(x, y) \, d(x, y)$ over all $f : V \times V \to [0, \infty)$ with

$$\sum_{y \in V} f(x, y) = \sum_{y \in V} f(y, x) + S(x) - T(x) \quad \text{for every } x \in V,$$

that is, over the nonnegative flows on the complete directed graph on $V$ whose net outflow at each vertex $x$ is $S(x) - T(x)$,
a unit of flow on the arc from $x$ to $y$ costing $d(x, y)$.

## Depends on

- [Finite set](../../../SetTheory/finite-sets/finite-set.md)
- [Metric on a set, as a function](../../../ComputerScience/machine-learning/unsupervised-learning/single-linkage-hierarchical-clustering/is-metric-fn.md)
- [Probability distributions on a finite set](../../../Probability/not-yet-classified/is-dist.md)
- [Coupling of two weight vectors](../../../Probability/not-yet-classified/part-17/finite-transport/is-coupling.md)
- [Transport cost of a plan](../../../Probability/not-yet-classified/part-17/finite-transport/transport-cost.md)
- [Earthmover value](../../../Probability/not-yet-classified/part-17/finite-transport/earthmover.md)
- [Path and cycle decomposition of real flows with supplies](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/flow-decompositions-separators-and-chain-covers/path-and-cycle-decomposition-of-real-flows-with-supplies.md)

## Proof depends on

- [Independent coupling](../../../Probability/not-yet-classified/part-17/finite-transport/is-coupling-mul.md): the product of the marginals gives a feasible point.
- [Is Compact feasible](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/is-compact-feasible.md): use pairs of inequalities for the marginal equalities. The entries of a coupling lie between zero and one.
- [A continuous function attains its minimum on a nonempty compact set](../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): the cost is continuous on the compact set of couplings.
- [Is Coupling to Net Supply Feasible](../../../ComputerScience/machine-learning/algorithmic-fairness/is-coupling-to-net-supply-feasible.md): the linked feasibility condition uses inequalities. The row and column sums of a coupling give equality at every vertex.

## Sources

- Gabriel Peyré and Marco Cuturi, *Computational Optimal Transport*, [arXiv:1803.00567v4](https://arxiv.org/abs/1803.00567v4), 18 March 2020 (journal reference: *Foundations and Trends in Machine Learning* 11, 2019, 355–607). [Equations (2.10)–(2.11), p. 14](https://arxiv.org/pdf/1803.00567v4#page=18) give the coupling minimum and [(2.17), p. 19](https://arxiv.org/pdf/1803.00567v4#page=23) identifies it with $W_1$ for the metric cost. [§6.3, pp. 99–100, especially (6.6)](https://arxiv.org/pdf/1803.00567v4#page=103) gives the nonnegative flow minimum with divergence equal to the difference of the two weight vectors. Here the graph is complete with both orientations and edge lengths given by the metric. Diagonal entries have zero cost and cancel in the balance.
- C. Dwork, M. Hardt, T. Pitassi, O. Reingold and R. Zemel, *Fairness Through Awareness*, ITCS 2012, [Definition 3.3 and Lemma 3.2](https://www.cs.toronto.edu/~zemel/documents/fairAwareItcs2012.pdf) (not read; unverified).
