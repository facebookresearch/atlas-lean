# Partition flips of a graph

Let $G$ be a finite simple graph and $\mathcal P$ a partition of its vertex set. A *$\mathcal P$-flip* of $G$ is a graph on the same vertices obtained by choosing unordered pairs of parts, allowing a part to be paired with itself. For each pair of distinct vertices, reverse their adjacency exactly when the pair of parts containing them was chosen. In particular, choosing a pair $(A,A)$ complements the graph induced by $A$ without creating loops.

A graph is a *$k$-flip* of $G$ if it is a $\mathcal P$-flip of $G$ for some partition $\mathcal P$ with at most $k$ parts. The bound is on the number of parts, not on the number of part pairs chosen.

## Depends on

## Proof depends on

## Sources

- S. Toruńczyk, [“Flip-width: Cops and Robber on dense graphs”](https://doi.org/10.1109/FOCS57990.2023.00045), FOCS 2023. [Full version, arXiv:2302.00352v3](https://arxiv.org/abs/2302.00352v3), §3.1 (graph conventions) and §5, opening paragraph before Remark 5.1 (partition flips and $k$-flips).
