# Isolating vertices by a flip

Let $S$ be a set of at most $k$ vertices of a finite simple graph $G$, where $k$ is a nonnegative integer. The graph obtained by deleting every edge incident to $S$, while keeping every vertex and every edge outside $S$, is a $(k+2^k)$-flip of $G$.

## Proof

Give each vertex of $S$ its own part. Group the remaining vertices $x$ by their neighborhoods $N_G(x)\cap S$. This uses at most $|S|+2^{|S|}$ parts. Between any two distinct parts of which at least one is a singleton from $S$, either all edges are present or none are. Flip each such unordered pair with all edges present, once. This removes exactly the edges incident to $S$, including those with both endpoints in $S$.

For $S=\{v\}$, the partition consists of $\{v\}$, its neighbors and its nonneighbors other than $v$, omitting empty parts. Only the pair joining $\{v\}$ to its neighbors needs to be flipped, if it is present.

## Depends on

- [Flips on a bounded vertex partition](flip-breakability-dependence/k-flips.md)

## Proof depends on

## Sources

- S. Toruńczyk, [“Flip-width: Cops and Robber on dense graphs”](https://doi.org/10.1109/FOCS57990.2023.00045), FOCS 2023. [Full version, arXiv:2302.00352v3](https://arxiv.org/abs/2302.00352v3), §2, “Flip-width” (one vertex), and §5, proof of Lemma 5.5 (the partition for a set of vertices).
