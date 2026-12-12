# Regular multigraph of a family of permutations (Schreier-type graph)

Given a finite set $V$ and a finite family of permutations $\sigma_k$ of $V$, $k \in K$, the permutation multigraph is the $2|K|$-regular multigraph on $V$ with labels $K \times \{+, -\}$: at a vertex $v$, the label $(k, +)$ leads to $\sigma_k(v)$ and the label $(k, -)$ leads to $\sigma_k^{-1}(v)$, and the rotation map pairs $(v, (k, +))$ with $(\sigma_k(v), (k, -))$.

## Expansion

Statement prerequisites:

- [Rotation map of a regular multigraph](../zig-zag-product-and-explicit-expanders/rotation-map.md)
- [Crossing Darts](boundary-darts.md)

## Sources

- S. Hoory, N. Linial, A. Wigderson, "Expander Graphs and Their Applications", Bulletin of the American Mathematical Society, 2006.
