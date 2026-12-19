# Euclidean closed hyper-rectangles

For a natural number $n \in \mathbb{N}$, the *full rectangular region family* $\mathbb{R}^n_{\mathrm{rect}}$ in $\mathbb{R}^n$ (modeled as the space of functions $\{0, \dots, n - 1\} \to \mathbb{R}$ with the product topology) is the set of all regions $s$ of $\mathbb{R}^n$ (nonempty regular closed subsets, as in [modal logics of topological relations](modal-logics-of-topological-relations.md)) for which there exists a family $(C_i)_{i \in \{0, \dots, n - 1\}}$ of subsets of $\mathbb{R}$ such that each $C_i$ is closed in $\mathbb{R}$, order-connected (containing every real number between any two of its elements) and nontrivial (containing at least two distinct real numbers), and $s$ consists of all functions $x : \{0, \dots, n - 1\} \to \mathbb{R}$ with $x(i) \in C_i$ for every $i$. Each factor $C_i$ is a non-singleton closed interval, which may be bounded, a closed ray or the whole real line $\mathbb{R}$. The definition applies to every $n \in \mathbb{N}$, including $n = 0$, where the empty product is the whole one-point space $\mathbb{R}^0$.

## Remarks

Lutz and Wolter introduce $\mathbb{R}^n_{\mathrm{rect}}$ for positive dimensions $n \geq 1$ (§2, p. 4) and note that it admits unbounded regions such as $\mathbb{R}^n$ (§4, p. 10). For the positive-dimensional region structures and logics built from this family, see [Full Euclidean concrete region structures](euclidean-region-structures.md) and [RCC8 modal validity over full Euclidean region families](rcc8-validity-over-euclidean-regions.md).

The source's claims beyond the statement above. In dimension $1$, the region structure of closed hyper-rectangles coincides with that of convex regular closed regions, $\mathfrak{R}(\mathbb{R}, \mathbb{R}_{\mathrm{rect}}) = \mathfrak{R}(\mathbb{R}, \mathbb{R}_{\mathrm{conv}})$, giving an interval structure analogous to Halpern and Shoham's temporal interval structures except that regular closedness excludes point-intervals (§2, p. 6).

## Sources

- C. Lutz and F. Wolter, "Modal logics of topological relations", *Logical Methods in Computer Science* 2(2), Paper 5, pp. 1–41, 2006, [doi:10.2168/LMCS-2(2:5)2006](https://doi.org/10.2168/LMCS-2(2:5)2006), [arXiv:cs/0605064v2](https://arxiv.org/abs/cs/0605064v2): Section 2, p. 4 ($\mathbb{R}^n_{\mathrm{rect}}$) and p. 6 (the one-dimensional interval structure), and Section 4, p. 10 (unbounded regions).
