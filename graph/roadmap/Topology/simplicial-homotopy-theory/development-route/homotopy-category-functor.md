# The homotopy category functor on simplicial sets

Fix a universe of small sets. The homotopy category functor $\operatorname{ho}$ sends each simplicial set $X$ in this universe to a small category $\operatorname{ho}(X)$. Its objects are the vertices of $X$. Its arrows are finite paths of composable edges modulo the relations below and their closure under concatenation. The empty path at each vertex represents its identity, and concatenation represents composition.

- A degenerate edge equals the identity at its vertex.
- For each $2$-simplex of $X$, write $e_{ij}$ for its edge from vertex $i$ to vertex $j$, where $0\le i<j\le 2$. Then $e_{12}\circ e_{01}=e_{02}$.

For a simplicial map $f:X\to Y$ between such simplicial sets, $\operatorname{ho}(f)$ is the functor from $\operatorname{ho}(X)$ to $\operatorname{ho}(Y)$ given by $f$ on vertices and on generating edges.

## Sources

- Mathlib, [SSet.hoFunctor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L608-L612), revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
