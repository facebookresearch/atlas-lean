# A bound on the power needed for negative entries

Let $M$ be a $d\times d$ matrix over $\mathbb Z\cup\{-\infty\}$, $d\ge1$, with max-plus multiplication. A finite entry $M_{ij}$ gives the arc $i\to j$ of that weight. Let $B$ be a nonnegative integer bounding all finite entries from above and set

$$L=d\big((d-1)B+1\big).$$

Every directed cycle has strictly negative total weight if and only if every entry of $M^L$ is strictly below zero, counting $-\infty$ as below zero. In particular this includes graphs with no cycles.

## Depends on

- [Semirings for weighted automata](../part-01/semirings-for-weighted-automata.md)
- [Walk in an arc network](../../../../../GraphTheory/directed-graphs/walks-and-edge-volumes-in-arc-networks/is-arc-walk.md)
- [Directed cycle of a digraph](../../../../../GraphTheory/directed-graphs/erd-s-p-sa-property-for-directed-cycles/is-directed-cycle.md): positive lengths, including loops.

## Proof depends on

- [Powers of a weighted adjacency matrix sum the weights of walks](../../../../../GraphTheory/algebraic-graph-theory/part-01/adj-matrix-pow-weighted-walk-sum.md): in the max-plus semiring on $\mathbb Z\cup\{-\infty\}$.

## Expansion

Interpret entries as maximal walk weights with prescribed endpoints. For the converse consider all starting positions on a cycle, even when its length does not divide $L$.

## Sources

Derived here. For the decision problems see L. Daviaud, P. Guillon and G. Merlet, *Comparison of max-plus automata and joint spectral radius of tropical matrices*, arXiv:1612.02647v2, §4, Theorems 3 and 4.
