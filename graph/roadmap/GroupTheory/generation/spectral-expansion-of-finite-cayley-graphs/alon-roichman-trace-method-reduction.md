# Alon–Roichman trace-method reduction

Let $G$ be a finite group of order $n\ge 2$. Fix any probability distribution on undirected Cayley graphs of $G$ of positive degree, multiple edges allowed, and let $A$ be the normalized adjacency matrix of the random graph. For a graph of positive degree $d$ and adjacency matrix $A_X$, this normalization is $A=A_X/d$; since the graph is undirected, $A$ is a real symmetric matrix.

Let $|\mu_1^*|$ be the largest absolute value of an eigenvalue of $A$ on $\mathbf{1}^{\perp}$, where $\mathbf{1}$ is the constant vector. For a positive integer $m$, let $P_{2m}$ be the probability, conditional on the chosen graph, that a random walk of length $2m$ returns to its starting vertex. Then

$$
E(|\mu_1^*|)
\le
\left(E(\operatorname{Tr}(A^{2m}))-1\right)^{1/(2m)}
=
\left(nE(P_{2m})-1\right)^{1/(2m)}.
$$

Here $E$ is expectation over the random graph and $\operatorname{Tr}$ is the matrix trace.

## Depends on

- [Spectral expander](../../../GraphTheory/graph-families-and-operations/expander-graphs/is-spectral-expander.md)
- [Finite Cayley graphs are vertex-transitive](../finite-cayley-and-schreier-graphs/cayley-graph-vertex-transitivity.md)
- [Trace of a matrix power as a sum over closed walks](../../../GraphTheory/algebraic-graph-theory/part-02/walks-and-powers-of-the-adjacency-matrix/trace-pow-eq-sum-prod-cyclic.md)

## Proof depends on

- The even-moment eigenvalue estimate in Section 2.1, immediately before equation (1).
- Jensen's inequality, as used in Section 2.1.
- [Trace of a matrix power as a sum over closed walks](../../../GraphTheory/algebraic-graph-theory/part-02/walks-and-powers-of-the-adjacency-matrix/trace-pow-eq-sum-prod-cyclic.md)
- [Finite Cayley graphs are vertex-transitive](../finite-cayley-and-schreier-graphs/cayley-graph-vertex-transitivity.md)

## Expansion

Attach pages for two standard facts the proof uses: that for a real symmetric matrix $A$ the trace of $A^{2m}$ is the sum of the $2m$-th powers of its eigenvalues, which gives $|\mu_1^*|^{2m}\le\operatorname{Tr}(A^{2m})-1$ because the constant vector has eigenvalue $1$; and Jensen's inequality for the concave function $x\mapsto x^{1/(2m)}$ on $[0,\infty)$.

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms 5(2) (1994), 271–284, Introduction (normalized adjacency) and Section 2.1, equation (1), [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203).
