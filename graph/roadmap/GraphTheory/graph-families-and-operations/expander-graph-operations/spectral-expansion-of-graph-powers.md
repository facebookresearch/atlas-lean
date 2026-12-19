# Powers of a regular multigraph: the spectral expansion is multiplicative

Let $V$ and $L$ be finite sets, and let $G$ be a [rotation map](../zig-zag-product-and-explicit-expanders/rotation-map.md) on $V \times L$: an involution $\mathrm{rot}_G$ of $V \times L$, where $\mathrm{rot}_G(v, i) = (w, j)$ means that the edge with label $i$ at $v$ leads to $w$ and carries label $j$ at $w$. It describes a $D$-regular undirected multigraph with $D = |L|$, loops and parallel edges allowed. Let $t \ge 1$ be an integer.

The $t$-th power $G^t$ is the rotation map on $V \times L^t$, where a label is an ordered tuple $(k_1, \dots, k_t)$ of labels of $G$, given by

$$\mathrm{rot}_{G^t}\bigl(v_0, (k_1, \dots, k_t)\bigr) = \bigl(v_t, (\ell_t, \dots, \ell_1)\bigr), \qquad \text{where } (v_s, \ell_s) = \mathrm{rot}_G(v_{s-1}, k_s) \text{ for } s = 1, \dots, t:$$

the label $(k_1, \dots, k_t)$ at $v_0$ leads to the vertex reached by following those labels in order, and its label at that vertex lists the return labels in reverse order. Each tuple is a separate dart at $v_0$ and contributes its own term to the normalized walk below, even when several tuples have the same endpoint, and even when two labels at one vertex are the two ends of one loop.

For a rotation map $H$ on $V \times K$ with $K$ finite, the [normalized walk](walk-operator.md) $W_H$ sends $f : V \to \mathbb{R}$ to

$$(W_H f)(v) = \frac{1}{|K|} \sum_{i \in K} f(w_i), \qquad \text{where } w_i \text{ is the first component of } \mathrm{rot}_H(v, i),$$

with the convention $1/0 = 0$, so that $W_H f = 0$ when $K$ is empty. The [absolute spectral expansion](spectral-expansion.md) $\lambda(H)$ is the infimum of the real numbers $c \ge 0$ such that $\mathbb{E}_v (W_H f)(v)^2 \le c^2\, \mathbb{E}_v f(v)^2$ for every $f : V \to \mathbb{R}$ with $\mathbb{E}_v f(v) = 0$, where $\mathbb{E}_v g(v) = \frac{1}{|V|} \sum_{v \in V} g(v)$ with the same convention $1/0 = 0$, so that every such average is $0$ when $V$ is empty.

Then:

- $|L^t| = D^t$, so $G^t$ is $D^t$-regular;
- the normalized walk of $G^t$ is the $t$-fold iterate of that of $G$: $W_{G^t} = W_G^t$;
- $\lambda(G^t) = \lambda(G)^t$.

The hypotheses allow $L$ to be empty ($D = 0$) and $V$ to have at most one element.

## Sources

- O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and new constant-degree expanders*, Ann. of Math. 155 (2002), 157–187, §2.3, p. 168, <https://arxiv.org/pdf/math/0406038v1#page=12> (the arXiv copy carries the journal's pagination): the definition of the $t$-th power by its rotation map, for vertex set $[N]$ and label set $[D]$, and Proposition 2.3, which states that $G^t$ is an $(N, D^t, \lambda^t)$-graph when $G$ is an $(N, D, \lambda)$-graph; its proof says that the normalized adjacency matrix of $G^t$ is the $t$-th power of that of $G$, so that every eigenvalue is raised to the $t$-th power.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009 (not read; unverified).
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §16.4.2, pp. 16.17–16.18 (297–298), <https://theory.cs.princeton.edu/complexity/book.pdf>: the matrix/path product, whose adjacency matrix is the product of the factors' adjacency matrices, and the power $G^k$ as its $k$-fold case; Lemma 16.28 states an upper bound on $\lambda$ of a path product, with its proof left as an exercise.
