# A unitary identity for the broadcast output

Let $\rho_0,\rho_1$ be invertible density operators on a nonzero finite-dimensional complex
Hilbert space $H$. Suppose a quantum channel $\Phi$ from operators on $H$ to operators on
$H\otimes H$ broadcasts both. Write $\tau_s=\Phi(\rho_s)$ for $s=0,1$ and
$M=M(\rho_0,\rho_1)$. Then $\rho_0=M\rho_1M$, and there is a unitary $W$ on $H\otimes H$
such that

$$
W\tau_0^{1/2}=\tau_0^{1/2}(M^{-1}\otimes M).
$$

Here the square roots are positive semidefinite.

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Broadcasting by a quantum channel](broadcasting.md)
- [Unitary evolution and elementary gates](../unitary-evolution-and-elementary-gates.md)
- [Operator for the fidelity measurement](fidelity-operator.md)
- [Square root by the continuous functional calculus](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/sqrt.md)

## Proof depends on

- [An optimal projective measurement for fidelity](optimal-measurement.md)
- [Identities from the two lifted measurements](lifted-identities.md)
- [Positive-operator-valued measurements and the Born rule](../../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)
- [Partial trace over the first factor](../../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-left.md)
- [Partial trace over the second factor](../../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-right.md)
- [Positive square roots are unique](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/mul-self-eq-mul-self-iff.md)

## Sources

- H. Barnum, C. M. Caves, C. A. Fuchs, R. Jozsa and B. Schumacher, *Noncommuting mixed states
  cannot be broadcast*, Physical Review Letters 76 (1996), 2818–2821. Version read:
  [arXiv:quant-ph/9511010v1](https://arxiv.org/abs/quant-ph/9511010v1), p. 5, Eq. (11),
  and pp. 8–9, Eqs. (19)–(27) and the argument between them.
