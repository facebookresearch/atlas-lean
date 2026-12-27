# Fractional isomorphism and two-variable counting logic

For finite simple undirected graphs $G,H$ of the same positive order, the following are equivalent:

- $G$ and $H$ satisfy the same sentences of $C^2$, first-order logic with counting using at most two variable names.
- $G$ and $H$ are fractionally isomorphic: their system $\mathrm{ISO}$ has a real solution.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Equivalence in $k$-variable counting logic](../pebble-games/counting-equivalence.md)
- [Fractional isomorphism and the system ISO](fractional-isomorphism.md)

## Proof depends on

- [Counting equivalence and equivalent stable partitions](counting-partitions.md)
- The matching of partition blocks by a doubly stochastic matrix and the stability of the induced partitions.

## Expansion

Separate the block-constant construction of a solution from the converse argument with
$XX^{\mathsf T}$ and $X^{\mathsf T}X$, where $X$ is the given solution. The latter needs
agreement of the class sizes and of the neighbor counts, not just stability in each graph.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §4.1, Theorem 4.3 (Tinhofer) and proof, pp. 15–16; Lemmas 3.7–3.8, p. 9, and Lemma 3.15 and Corollary 3.16, pp. 12–13.
