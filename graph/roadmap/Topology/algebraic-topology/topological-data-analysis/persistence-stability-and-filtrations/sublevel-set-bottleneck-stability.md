# Sublevel-set persistence bottleneck stability

For any two real-valued functions $f, g$ on a topological space whose sublevel-set persistent homology modules are pointwise finite-dimensional (or q-tame), the bottleneck distance between their persistence diagrams is bounded by the uniform norm $\|f - g\|_\infty$.

Let $X$ be a topological space, let $k \ge 0$ be an integer, and let $\mathbb{F}$ be a field. Let $f, g \colon X \to \mathbb{R}$ be functions whose sublevel-set filtrations $X_t^f = f^{-1}((-\infty, t])$ and $X_t^g = g^{-1}((-\infty, t])$ ($t \in \mathbb{R}$) have pointwise finite-dimensional (or q-tame) singular homology persistence modules $H_k(X_\bullet^f; \mathbb{F})$ and $H_k(X_\bullet^g; \mathbb{F})$ (for example, tame continuous functions on a triangulable space). Put $\delta = \|f - g\|_\infty = \sup_{x \in X} |f(x) - g(x)| \in [0, +\infty]$. Then for every $t \in \mathbb{R}$ the inclusions

$$X_t^f \subseteq X_{t + \delta}^g, \qquad X_t^g \subseteq X_{t + \delta}^f$$

induce a $\delta$-interleaving between $H_k(X_\bullet^f; \mathbb{F})$ and $H_k(X_\bullet^g; \mathbb{F})$, and therefore the persistence diagrams satisfy

$$d_B\bigl(\mathrm{Dgm}_k(f), \mathrm{Dgm}_k(g)\bigr) \le \|f - g\|_\infty.$$

When $\|f - g\|_\infty = +\infty$, the inequality holds trivially in $[0, +\infty]$.

## Depends on

- [$\delta$-interleaving](../persistence-modules-and-barcodes/interleaving.md)
- [Bottleneck distance between barcodes](../persistence-modules-and-barcodes/bottleneck-dist.md)
- [Isometry theorem for interleaving and bottleneck distances](interleaving-distance-and-isometry-theorem.md)

## Proof depends on

- [Algebraic stability theorem](../persistence-modules-and-barcodes/is-matching-of-interleaving.md)
- [Isometry theorem for interleaving and bottleneck distances](interleaving-distance-and-isometry-theorem.md)

## Sources

- D. Cohen-Steiner, H. Edelsbrunner, and J. Harer, [Stability of persistence diagrams](https://doi.org/10.1007/s00454-006-1276-5), *Discrete & Computational Geometry* 37 (2007), 103–120, Stability Theorem (p. 111).
- F. Chazal, V. de Silva, M. Glisse, and S. Oudot, [*The Structure and Stability of Persistence Modules*](https://doi.org/10.1007/978-3-319-42545-0), SpringerBriefs in Mathematics, Springer, 2016, §5.4.
