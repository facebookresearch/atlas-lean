# Maximum principle: harmonic functions on a connected regular multigraph are constant

Let $V$ be a finite vertex set and $L$ a finite nonempty set of edge labels, and let $\mathrm{rot}$ be a [rotation map](../../../graph-families-and-operations/expansion-and-mixing/zig-zag-product-and-explicit-expanders/rotation-map.md) on $V \times L$. It describes an undirected multigraph, loops and parallel edges allowed, in which every vertex has degree $D = \lvert L\rvert > 0$. Write $v[i]$ for the first component of $\mathrm{rot}(v, i)$, the endpoint of the edge with label $i$ at $v$. The underlying simple graph joins two distinct vertices $v$ and $w$ when $v[i] = w$ or $w[i] = v$ for some label $i$; assume that it is connected, which includes that $V$ is nonempty. The [walk](../../../graph-families-and-operations/expansion-and-mixing/expander-graph-operations/walk-operator.md) $W$ sends $f : V \to \mathbb{R}$ to

$$(Wf)(v) = \frac1D \sum_{i \in L} f(v[i]),$$

the average of $f$ over the $D$ labels at $v$, counting neighbours with multiplicity. Its matrix is $\frac1D A$, where $A_{vw}$ is the number of labels $i$ with $v[i] = w$. Then:

1. a function $f : V \to \mathbb{R}$ satisfies $Wf = f$ if and only if $f$ is constant;
2. $1$ has algebraic multiplicity one as an eigenvalue of $W$: it is a root of multiplicity exactly one of the characteristic polynomial of $\frac1D A$.

When $V$ has one vertex, every function is constant and $\frac1D A$ is the $1 \times 1$ matrix $(1)$.

## Remarks

The source's claims beyond the statement above. For a finite undirected $d$-regular graph with $d>0$ and $n\ge 2$ vertices whose adjacency matrix has eigenvalues $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_n$, the top eigenvalue is $\lambda_1 = d$ with a constant eigenvector, and the graph is connected if and only if $\lambda_1 > \lambda_2$ (Hoory, Linial and Wigderson, §2.3, p. 453). The normalized adjacency matrix $\frac1d A$ is the transition matrix of the random walk, and the uniform distribution is stationary for it (§3.1, p. 459).

## Sources

- S. Hoory, N. Linial, A. Wigderson, "Expander Graphs and Their Applications", Bulletin of the American Mathematical Society, 2006: §2.3, p. 453 (the top adjacency eigenvalue $d$ of a $d$-regular graph, its constant eigenvector, and connectivity as $\lambda_1 > \lambda_2$) and §3.1, p. 459 (the normalization $\frac1d A$) (not read; unverified). The statement in terms of a rotation map, fixed functions and the algebraic multiplicity of the eigenvalue $1$, including the one-vertex case, is not stated there; it is derived here.
- S. Arora, B. Barak, "Computational Complexity: A Modern Approach", Cambridge University Press, 2009 (not read; unverified).
