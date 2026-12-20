# Spectral expansion of the tensor product of rotation maps

Let $G$ be a $D$-regular multigraph on $V$ (rotation map on $V \times L$) and $H$ a $D'$-regular multigraph on $V'$ (rotation map on $V' \times L'$). The tensor product $G \otimes H$ is the $DD'$-regular multigraph on $V \times V'$ whose rotation map sends $((v, v'), (i, i'))$ to $((w, w'), (j, j'))$ where $(w, j) = \mathrm{rot}_G(v, i)$ and $(w', j') = \mathrm{rot}_H(v', i')$: one step in each factor simultaneously. Then

$$\lambda(G \otimes H) \le \max\{\lambda(G), \lambda(H)\},$$

with equality when both factors have nonempty vertex and label sets; here $\lambda$ is the spectral expansion.

## Expansion

Statement prerequisites:

- [Walk Lambda](spectral-expansion.md)
- [Rotation map of a regular multigraph](../zig-zag-product-and-explicit-expanders/rotation-map.md)

## Sources

- O. Reingold, S. Vadhan, A. Wigderson, "Entropy Waves, the Zig-Zag Graph Product, and New Constant-Degree Expanders", Annals of Mathematics, 2002.
- S. Hoory, N. Linial, A. Wigderson, "Expander Graphs and Their Applications", Bulletin of the American Mathematical Society, 2006.
- S. Arora, B. Barak, "Computational Complexity: A Modern Approach", Cambridge University Press, 2009.
