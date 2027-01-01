# Broadcasting by a quantum channel

Let $A$ and $B$ be copies of a nonzero finite-dimensional complex Hilbert space $H$.
Let $\Phi$ be a quantum channel from operators on $H$ to operators on $A\otimes B$.
It *broadcasts* a density operator $\rho$ on $H$ if

$$
\operatorname{Tr}_B\Phi(\rho)=\rho
\quad\text{and}\quad
\operatorname{Tr}_A\Phi(\rho)=\rho.
$$

A set of density operators on $H$ is *broadcastable* if one channel broadcasts every member
of the set. Only the two reduced states are prescribed, not the correlations between them.

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Partial trace over the first factor](../../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-left.md)
- [Partial trace over the second factor](../../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-right.md)

## Sources

- H. Barnum, J. Barrett, M. Leifer and A. Wilce, *A Generalized No-Broadcasting Theorem*,
  Physical Review Letters 99 (2007), 240501. Version read:
  [arXiv:0707.0620v1](https://arxiv.org/abs/0707.0620v1), p. 1, second paragraph;
  p. 2, quantum transformations and marginal states; p. 3, first paragraph.
