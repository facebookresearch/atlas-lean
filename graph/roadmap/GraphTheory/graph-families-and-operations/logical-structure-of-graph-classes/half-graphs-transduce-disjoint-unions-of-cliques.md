# Half-graphs transduce the disjoint unions of cliques

The class of half-graphs [transduces](first-order-transduction-of-graph-classes.md) the class of all finite disjoint unions of cliques. Here the half-graph $H_n$ has vertices $a_1, \dots, a_n, b_1, \dots, b_n$ and edges $a_i b_j$ for $1 \le i < j \le n$.

Explicitly: let $F$ be a disjoint union of cliques on the vertices $1, \dots, n$, numbered so that each clique is a block of consecutive integers (every disjoint union of cliques with $n$ vertices is isomorphic to one of this form). Colour $b_j$ with colour $2$ when $j$ is the smallest element of its block, colour every other vertex of $H_n$ with colour $1$, and let

$$
\varphi(x, y) = \forall z\,\bigl(C_2(z) \to (E(x, z) \leftrightarrow E(y, z))\bigr).
$$

Then for $i \ne k$, $\varphi(a_i, a_k)$ holds exactly when $i$ and $k$ lie in the same block, so $F$ is isomorphic to the subgraph of $\varphi(H_n)$ induced by $a_1, \dots, a_n$.

With the strict convention $i < j$ for the edges of $H_n$, colouring the largest element of each block instead does not work: already for the single block $\{1, 2\}$, $\varphi(a_1, a_2)$ fails.

## Depends on

- [First-order transductions of graph classes](first-order-transduction-of-graph-classes.md)

## Proof depends on

None.

## Expansion

A good expansion first compares the statement with Example 8.1 of the paper cited below: which element of each block is coloured there, and whether the edges $a_i b_j$ are taken for $i < j$ or for $i \le j$. It then states separately which vertices $b_j$ are adjacent to exactly one of $a_i$ and $a_k$, as a lemma on the graph $H_n$, and the value of $\varphi(a_i, a_k)$ in the coloured graph.

## Sources

- S. Toruńczyk, "Flip-width: Cops and Robber on dense graphs", FOCS 2023, 663–700, [doi:10.1109/FOCS57990.2023.00045](https://doi.org/10.1109/FOCS57990.2023.00045), full version arXiv:2302.00352v3, Section 8.1, Example 8.1, which shows that half-graphs transduce disjoint unions of cliques and colours the largest element of each block (not read; unverified). The colouring by the smallest element and the check are derived here.
