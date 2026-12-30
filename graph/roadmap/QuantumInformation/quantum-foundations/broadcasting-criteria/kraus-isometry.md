# Isometric dilation from Kraus operators

Let $X,Y$ be nonzero finite-dimensional complex Hilbert spaces. Let $\Phi$ be a quantum
channel from operators on $X$ to operators on $Y$ with a Kraus representation by linear maps
$K_a:X\to Y$ for $1\le a\le r$, where $r$ is a positive integer. Thus, for density operators
$\rho$ on $X$,

$$
\Phi(\rho)=\sum_{a=1}^r K_a\rho K_a^*,\qquad \sum_{a=1}^r K_a^*K_a=I_X.
$$

Let $E$ be an environment with orthonormal basis $(e_a)_{a=1}^r$. The linear map
$V:X\to Y\otimes E$ defined by

$$
V\psi=\sum_{a=1}^r (K_a\psi)\otimes e_a
$$

is an isometry, meaning $V^*V=I_X$, and $\operatorname{Tr}_E(V\rho V^*)=\Phi(\rho)$ for every
density operator $\rho$ on $X$.

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Finite-family completely positive map](../../../Analysis/operator-algebras/completely-positive-maps-and-kraus-families/kraus/kraus.md)
- [Partial trace over the second factor](../../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-right.md)

## Proof depends on

- [Characterization of the partial trace by the product rule](../../../LinearAlgebra/linear-maps-and-duality/partial-trace/remaining-clauses-of-partial-trace-and-reduced-states.md)

## Sources

- J. Preskill, *Lecture Notes for Ph219/CS219: Quantum Information*, Caltech,
  [Chapter 3, October 2018 update](https://www.preskill.caltech.edu/ph219/chap3_15.pdf),
  §3.3.1, p. 21, Eq. (3.75) and the completeness relation following it; §3.3.2, p. 22,
  Eq. (3.80) and the paragraph following it.
