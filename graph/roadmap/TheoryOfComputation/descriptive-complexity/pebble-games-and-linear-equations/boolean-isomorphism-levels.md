# Boolean isomorphism equations at integer and intermediate levels

For two finite nonempty simple graphs with adjacency matrices $A,B$ and $k\ge2$, use weights $X_p\in\{0,1\}$ indexed by sets of vertex pairs. Read sums as disjunctions and products as conjunctions. In $\mathrm{B\text{-}ISO}(k-1)$, use sets of size at most $k-1$; in $\mathrm{B\text{-}ISO}(k-\tfrac12)$, use sets of size at most $k$. In both systems:

- Normalize by $X_{\varnothing}=1$. Impose continuity at every positive level through the maximum set size.
- For every $1\le\ell<k$, impose compatibility both for $A,B$ and for $A^c,B^c$, the adjacency matrices of the **loop-free** complements. A complement edge joins distinct vertices not adjacent in the original graph.
- Impose matching: a set of two pairs sharing exactly one endpoint has weight zero whenever its variable occurs.

At level one the matrix of singleton weights has no zero row or column and satisfies $AX=XB$ and $A^cX=XB^c$ in Boolean arithmetic. The two vertex sets need not have the same size.

## Depends on

- [Continuity and adjacency equations for graph isomorphism](isomorphism-equations.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, “Pebble games and linear equations”, *Journal of Symbolic Logic* **80** (2015), 797–844 ([published paper](https://doi.org/10.1017/jsl.2015.28)); [arXiv v3](https://arxiv.org/abs/1204.1990v3), §4.2, Definition 4.5; §5.3, pp. 47–48, including the level labels and the sentence specifying the extra continuity level.
