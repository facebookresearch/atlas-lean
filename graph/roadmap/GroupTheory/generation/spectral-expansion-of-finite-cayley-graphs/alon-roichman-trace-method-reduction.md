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

- [Spectral expander](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/expander-graphs/is-spectral-expander.md)
- [Finite Cayley graphs are vertex-transitive](../finite-cayley-and-schreier-graphs/cayley-graph-vertex-transitivity.md)
- [Undirected Schreier coset multigraph of a finite group](../finite-cayley-and-schreier-graphs/schreier-coset-graph.md), for the trivial subgroup and the symmetric multiset of steps
- [Multigraph](../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogeny-volcanoes/multigraph.md)
- [Degree of a vertex in a multigraph](../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogeny-volcanoes/degree.md)
- [Rotation map of a regular multigraph](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/zig-zag-product-and-explicit-expanders/rotation-map.md)
- [Adjacency matrix of a rotation map](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/zig-zag-product-and-explicit-expanders/adj-matrix.md)
- [Transition matrix of a random walk on a group](../../../Probability/markov-chains/mixing-times-and-card-shuffling/card-shuffling-and-cutoff/walk-matrix.md)
- [Trace of a square matrix](../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md)
- [Group](../../group-basics/group.md)
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Trace of a matrix power $A^n$, $n \ge 1$, as a sum over closed walks](../../../GraphTheory/algebraic-graph-theory/part-02/walks-and-powers-of-the-adjacency-matrix/trace-pow-eq-sum-prod-cyclic.md)
- [Finite Cayley graphs are vertex-transitive](../finite-cayley-and-schreier-graphs/cayley-graph-vertex-transitivity.md), for left translations
- [Entries of the matrix power $A^{k+1}$ as sums over walks](../../../GraphTheory/algebraic-graph-theory/part-02/walks-and-powers-of-the-adjacency-matrix/pow-succ-apply-eq-sum-prod-cons-snoc.md)
- [The adjacency matrix of a rotation map is symmetric](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/zig-zag-product-and-explicit-expanders/adj-matrix-transpose.md)
- [Normalized Walk eq mul Vec](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/expander-graph-operations/normalized-walk-eq-mul-vec.md), for the adjacency matrix divided by the degree
- [Normalized Walk const](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/expander-graph-operations/normalized-walk-const.md), for the constant eigenvector
- [Absolute spectral expansion as the largest eigenvalue modulus on mean-zero functions](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/expander-graph-operations/walk-lambda-is-greatest-abs-eigenvalue.md)
- [Trace of a standard matrix function](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-spectral-norm-of-hermitian-matri/trace-exponential/trace-cfc-eq-sum.md), for the sum over eigenvalues
- [Jensen's inequality for concave utility on an interval](../../../Economics/choice-and-utility/arrow-pratt-measures-of-risk-aversion/jensen-for-concave-utility-on-an-interval.md)

## Expansion

- The return probability formula $\Pr_v(X_r=v)=(P^r)_{vv}$ at each time $r\ge 1$ for the walk $X$ started at $v$ on a finite multigraph with positive degrees. Here $P_{vw}=m(v,w)/d(v)$ for edge multiplicity $m(v,w)$ and degree $d(v)$.
- Invariance of Cayley multigraph edge multiplicities and return probabilities under left translation.
- Concavity of $x\mapsto x^{1/(2m)}$ on $[0,\infty)$ for positive integers $m$.

## Sources

- N. Alon and Y. Roichman, *Random Cayley graphs and expanders*, Random Structures & Algorithms 5(2) (1994), 271–284, Introduction (normalized adjacency) and Section 2.1, equation (1), [DOI: 10.1002/rsa.3240050203](https://doi.org/10.1002/rsa.3240050203).
