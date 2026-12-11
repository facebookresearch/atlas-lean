# Half-graphs transduce disjoint unions of cliques

For $n\ge 0$, the half-graph $H_n$ has vertices $a_1,\ldots,a_n,b_1,\ldots,b_n$ and exactly the edges $a_i b_j$ with $1\le i<j\le n$. The class of all $H_n$ [transduces](first-order-graph-transductions.md) the class of all finite disjoint unions of cliques, including the empty graph.

## Proof

Number the vertices of a disjoint union of cliques $F$ from $1$ to $n$ so that each clique is a consecutive block. In $H_n$, give $b_j$ colour $2$ precisely when $j$ is the **smallest** index of a block. Give all remaining vertices colour $1$. Use the same formula for every $F$:

$$
\varphi(x,y)=\forall z\,\bigl(C_2(z)\to(E(x,z)\leftrightarrow E(y,z))\bigr).
$$

For $i<k$, vertex $b_j$ is adjacent to $a_i$ exactly when $i<j$, and to $a_k$ exactly when $k<j$. Thus it distinguishes the two vertices exactly when $i<j\le k$. If $i$ and $k$ belong to the same block, no block starts in that interval. If they belong to different blocks, the start of $k$'s block lies in the interval and its marked vertex distinguishes them. Hence $\varphi(a_i,a_k)$ holds exactly for pairs in the same block. Keeping just $a_1,\ldots,a_n$ gives an induced copy of $F$. When $n=0$ the retained set is empty.

## Remarks

Example 8.1 of the cited full version says “largest element.” Under its strict convention $i<j$, that would mark $b_2$ for a single block $\{1,2\}$: $b_2$ sees $a_1$ but not $a_2$, so the required edge would be absent. Marking block starts keeps the source's half-graph and formula unchanged.

## Depends on

- [First-order transductions of graph classes](first-order-graph-transductions.md)

## Proof depends on

## Sources

- S. Toruńczyk, [“Flip-width: Cops and Robber on dense graphs”](https://doi.org/10.1109/FOCS57990.2023.00045), FOCS 2023. [Full version, arXiv:2302.00352v3](https://arxiv.org/abs/2302.00352v3), §8.1, Example 8.1 (the transduction, the strict half-graph convention and the two-colour formula).
