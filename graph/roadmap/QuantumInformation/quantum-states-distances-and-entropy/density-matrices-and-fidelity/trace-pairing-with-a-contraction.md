# Trace pairing with a contraction

Let $X$ and $A$ be complex square matrices of the same finite size. If $A$ is a contraction, meaning that $\|Av\|_2\le \|v\|_2$ for every vector $v$ in the Euclidean norm, then

$$
|\operatorname{Tr}(XA)|\le \|X\|_1,
$$

where $\|X\|_1$ is the sum of the singular values of $X$. Neither matrix has to be Hermitian, and $A$ need not be unitary. For matrices of size zero both sides vanish.

## Depends on

- [Trace of a square matrix](../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md)
- [Bounded linear operators and the operator norm](../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Trace norm and trace distance](trace-norm-and-trace-distance.md)

## Proof depends on

- [Singular value decomposition of a complex matrix](../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/complex-singular-value-decomposition.md)
- [Trace of a product in either order](../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace-mul-comm.md)
- [Cauchy–Schwarz inequality](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), to bound each matrix coefficient between unit vectors by one

## Expansion

- A verified reference for the trace bound on the entire operator norm unit ball.

## Sources

- Cédric Bény and Ognyan Oreshkov, *General conditions for approximate quantum error correction and near-optimal recovery channels*, Physical Review Letters **104**, 120501 (2010), doi:10.1103/PhysRevLett.104.120501; arXiv:0907.5391v4, p. 2, for the trace bound in the proof of Theorem 1 (not read; unverified).

The statement in this form is derived here.
