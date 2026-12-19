# Fourth moments decay along expander walks

Let $G$ be a regular multigraph on a finite vertex set $V$, given by a rotation map with a finite set of edge labels at each vertex, let $W$ be its [normalized walk operator](../../graph-families-and-operations/expander-graph-operations/walk-operator.md) (the zero operator when the degree is zero) and $\lambda = \lambda(G)$ its absolute [spectral expansion](../../graph-families-and-operations/expander-graph-operations/spectral-expansion.md). Write $\mathbb{E}_v$ for the average over the vertices, taken as zero when $V$ is empty.

1. For every $f : V \to \mathbb{R}$, $\mathbb{E}_v (Wf)(v)^4 \le \mathbb{E}_v f(v)^4$: $W$ never increases fourth moments.
2. For every $f : V \to \mathbb{R}$ with $\mathbb{E}_v f(v) = 0$ and all integers $s, t \ge 0$,

    $$\mathbb{E}_v \bigl(W^{s+t} f\bigr)(v)^4 \le \bigl(\lambda^{4s} + \lambda^{2t}\bigr)\, \mathbb{E}_v f(v)^4, \qquad\text{and}\qquad \mathbb{E}_v \bigl(W^{2t} f\bigr)(v)^4 \le 2\lambda^{2t}\, \mathbb{E}_v f(v)^4.$$

## Sources

- D. Rudolf, *Explicit error bounds for Markov chain Monte Carlo*, arXiv:1108.3201v2, §2.1, Lemma 2.6, p. 15, the one-step $L^4$ contraction for a transition matrix with a stationary distribution. The two decay bounds for mean-zero functions and the cases of degree zero or no vertices are derived here.
- S. Hoory, N. Linial, A. Wigderson, "Expander Graphs and Their Applications", Bulletin of the American Mathematical Society, 2006 (not read; unverified).
- S. P. Vadhan, "Pseudorandomness", Foundations and Trends in Theoretical Computer Science, 2012.
