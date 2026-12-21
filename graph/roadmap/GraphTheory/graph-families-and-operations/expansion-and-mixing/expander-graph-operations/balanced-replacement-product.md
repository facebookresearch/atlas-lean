# Balanced replacement product of rotation maps

Let $G$ be a rotation map on $V$ with labels $K$ (a regular multigraph on $V$ whose edge labels at each vertex are the elements of $K$) and $H$ a rotation map on $K$ with labels $L$, so the vertices of $H$ are the edge labels of $G$. The balanced replacement product $G \circledR H$ is the rotation map on $V \times K$ with labels $L \sqcup L$:
- a label $i$ in the first copy of $L$ moves inside the cloud $\{v\} \times K$ along the corresponding edge of $H$: if $\mathrm{rot}_H(k, i) = (k', j)$, it sends $(v, k)$ to $(v, k')$ with return label $j$ in the first copy;
- a label $i$ in the second copy follows the edge of $G$: it sends $(v, k)$ to $\mathrm{rot}_G(v, k)$ with return label $i$ in the second copy, so for finite $L$ each edge of $G$ is repeated $|L|$ times.

For finite $L$ the product is $2|L|$-regular; for empty $L$ it has no edges. No finiteness or nonemptiness is needed for the rotation map.

## Remarks

For finite $V$, $K$ and nonempty finite $L$, [the normalized walk operator of $G \circledR H$ is $\frac12(\tilde B + \tilde A)$](balanced-replacement-normalized-mul-vec.md), where $\tilde B$ applies the normalized walk of $H$ in every cloud and $\tilde A$ is the pullback along $\mathrm{rot}_G$.

## Sources

- O. Reingold, S. Vadhan, A. Wigderson, "Entropy Waves, the Zig-Zag Graph Product, and New Constant-Degree Expanders", Annals of Mathematics, 2002.
- S. Arora, B. Barak, "Computational Complexity: A Modern Approach", Cambridge University Press, 2009.
