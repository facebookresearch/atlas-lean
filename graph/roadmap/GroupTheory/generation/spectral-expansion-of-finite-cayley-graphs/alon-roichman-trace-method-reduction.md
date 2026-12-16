# Alon–Roichman trace-method reduction

Let $G$ be a finite [group](../../group-basics/group.md) of order $n\ge 2$. Fix any [probability distribution](../../../Probability/foundations/probability-measures/is-probability-measure.md) on undirected Cayley graphs of $G$ of positive degree, multiple edges allowed, and let $A$ be the normalized adjacency matrix of the random graph. For a graph of positive degree $d$ and adjacency matrix $A_X$, this normalization is $A=A_X/d$.

Let $|\mu_1^*|$ be the largest absolute value of an [eigenvalue](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) of $A$ on $\mathbf{1}^{\perp}$, where $\mathbf{1}$ is the constant vector. For a positive integer $m$, let $P_{2m}$ be the probability, conditional on the chosen graph, that a random walk of length $2m$ returns to its starting vertex. Then the [expected value](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md) $E(|\mu_1^*|)$ over the random graph satisfies the following bound in terms of the trace $\operatorname{Tr}(A^{2m})$:

$$
E(|\mu_1^*|)
\le
\left(E(\operatorname{Tr}(A^{2m}))-1\right)^{1/(2m)}
=
\left(nE(P_{2m})-1\right)^{1/(2m)}.
$$

## Depends on

- [Spectral expander](../../../GraphTheory/graph-families-and-operations/expander-graphs/is-spectral-expander.md)
- [Finite Cayley graphs are vertex-transitive](../finite-cayley-and-schreier-graphs/cayley-graph-vertex-transitivity.md)
- [Trace of a matrix power $A^n$, $n \ge 1$, as a sum over closed walks](../../../GraphTheory/algebraic-graph-theory/part-02/walks-and-powers-of-the-adjacency-matrix/trace-pow-eq-sum-prod-cyclic.md)
- [Group](../../group-basics/group.md)
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Trace of a matrix power $A^n$, $n \ge 1$, as a sum over closed walks](../../../GraphTheory/algebraic-graph-theory/part-02/walks-and-powers-of-the-adjacency-matrix/trace-pow-eq-sum-prod-cyclic.md)
- [Finite Cayley graphs are vertex-transitive](../finite-cayley-and-schreier-graphs/cayley-graph-vertex-transitivity.md)
- [Multigraph](../../../AlgebraicGeometry/elliptic-curves/isogeny-volcanoes/multigraph.md)

## Expansion

- Define the Cayley [multigraph](../../../AlgebraicGeometry/elliptic-curves/isogeny-volcanoes/multigraph.md) of a finite group with respect to a list of elements (used without definition in Alon and Roichman, 1994, Section 2.1).
- Define the random walk on a finite multigraph (used without definition in Alon and Roichman, 1994, Section 2.1).
- Define the adjacency matrix of a finite multigraph (used without definition in Alon and Roichman, 1994, Section 2.1).
- Define the trace of a square matrix (used without definition in Alon and Roichman, 1994, Section 2.1).
- Prove that for a real symmetric matrix $A$ with eigenvalues $\lambda_i$, $\operatorname{Tr}(A^{2m})=\sum_i\lambda_i^{2m}$ (used without proof in Alon and Roichman, 1994, Section 2.1).
- Prove Jensen's inequality for the concave function $x\mapsto x^{1/(2m)}$ on $[0,\infty)$ (used without proof in Alon and Roichman, 1994, Section 2.1).

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms 5(2) (1994), 271–284, Introduction (normalized adjacency) and Section 2.1, equation (1), [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203).
