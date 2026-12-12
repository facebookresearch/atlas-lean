# A uniform color bound for highly recursive graphs

Fix an integer $k\ge 1$. If a highly recursive graph $G$ admits a $k$-coloring, then $\chi_r(G)\le 2k-1$. Given an index for $G$ **as a highly recursive graph**, a computable procedure produces an index for a recursive $(2k-1)$-coloring. The input does not include a $k$-coloring.

## Proof sketch

For $k=1$ the graph has no edges and the constant coloring suffices. For $k\ge 2$, Gasarch's proof fixes vertex colors in order. At a finite stage the boundary consists of the colored vertices with an uncolored neighbor. Maintain a proper partial coloring in which the entire boundary uses just one of the two palettes $\{1,\ldots,k-1\}$ and $\{k+1,\ldots,2k-1\}$; color $k$ belongs to neither.

If the next vertex is uncolored, take it together with all uncolored vertices within distance two of a colored vertex. The neighborhood program computes this finite set. Search for a proper coloring of its induced graph using the opposite palette together with color $k$. Such a coloring exists by $k$-colorability, and its colors can be permuted so that the next vertex does not get color $k$.

Uncolor the vertices of color $k$ that still touch uncolored vertices. The distance-two buffer keeps these vertices away from the old colored set, so no old color is erased. The next vertex stays colored, and the new boundary uses only the opposite palette. Thus a vertex's final color can be computed by running the finite stages through its turn.

## Depends on

- [Highly recursive graphs](highly-recursive-graphs.md)
- [The recursive chromatic number](recursive-chromatic-number.md)

## Proof depends on

## Sources

- W. Gasarch, [A survey of recursive combinatorics](https://www.cs.umd.edu/~gasarch/papers/rcombsur.pdf), *Handbook of Recursive Mathematics*, vol. 2 (1998), §5.4, Theorem 5.21 and its proof, pp. 41–42 of the author's copy. Gasarch credits Schmerl [145] and, independently, Carstens and Pappinghaus [30].
