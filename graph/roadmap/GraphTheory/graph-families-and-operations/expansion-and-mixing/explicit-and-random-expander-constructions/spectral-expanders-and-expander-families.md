# Spectral expanders and expander families

Let $n$ and $d$ be non-negative integers and $\lambda$ a real number. A graph $G=(V,E)$ is an $(n,d,\lambda)$-spectral expander if $|V|=n$, the degree of $G$ is $d$, $G$ is connected, and the second-largest [eigenvalue](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) of the [adjacency matrix](../../../algebraic-graph-theory/graph-spectra/adjacency-operators-and-periodicity-of-digraphs/adj-matrix.md) $A(G)$ is at most $d(1-\lambda)$.

A $(d,\lambda)$-expander family is a sequence of graphs $(G_n)$ such that $G_n$ is an $(n,d,\lambda)$-spectral expander for each $n$, and a description of $G_n$ can be generated in [time polynomial](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time.md) in $n$.

## Depends on

- [Polynomial-time computable functions](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)
- [Adj Matrix](../../../algebraic-graph-theory/graph-spectra/adjacency-operators-and-periodicity-of-digraphs/adj-matrix.md)
- [Eigenvalues of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)

## Proof depends on

None.

## Sources

- E. Culf, K. Mastel, C. Paddock and T. Spirig, "The quantum smooth label cover problem is undecidable", ICALP 2026, LIPIcs 374, article 71, doi:10.4230/LIPIcs.ICALP.2026.71: Definition 19 (p. 71:17).

## Related results

- [Explicit arithmetic constant-degree expanders on every number of vertices](arithmetic-expanders-on-every-vertex-count.md)
