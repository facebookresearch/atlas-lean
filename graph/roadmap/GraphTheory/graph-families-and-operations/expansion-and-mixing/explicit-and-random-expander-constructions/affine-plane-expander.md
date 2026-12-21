# The affine-plane expander over a finite field

Let $K$ be a finite field. The affine-plane graph is the $|K|$-regular multigraph on $K \times K$ in which each vertex $(a, b)$ is joined to the $|K|$ points $(c, ac - b)$ with $c \in K$, the points of the line $\{(x, y) : y = ax - b\}$. Write $W$ for its normalized adjacency matrix, the transition matrix of its random walk, acting on functions $f : K \times K \to \mathbb{R}$; write $\mathbb{E}_p f(p)$ for the average of $f$ over all points $p \in K \times K$, and, for $a \in K$, $\mathbb{E}_{y \in K} f(a, y)$ for its average over the row $\{a\} \times K$. For every such $f$ and every vertex $(a, b)$, two steps of its walk give

$$(W^2 f)(a, b) = \mathbb{E}_p f(p) + \frac{1}{|K|}\Bigl(f(a, b) - \mathbb{E}_{y \in K} f(a, y)\Bigr),$$

and its spectral expansion is at most $\sqrt{1/|K|}$.

## Depends on

- [Walk Lambda](../expander-graph-operations/spectral-expansion.md)

## Sources

- O. Reingold, S. Vadhan, A. Wigderson, "Entropy Waves, the Zig-Zag Graph Product, and New Constant-Degree Expanders", Ann. of Math. 155 (2002), 157–187, §5.1, Lemma 5.1 and, in its proof, the formula for the square of the normalized adjacency matrix (defined in §1.2); read in the published version on arXiv, <https://arxiv.org/abs/math/0406038v1>.
