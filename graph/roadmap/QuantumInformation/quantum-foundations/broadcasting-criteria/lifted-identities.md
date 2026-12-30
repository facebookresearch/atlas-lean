# Identities from the two lifted measurements

Let $\rho_0,\rho_1$ be invertible density operators on an $n$-dimensional complex Hilbert space
$H$, where $1\le n<\infty$. Suppose a quantum channel $\Phi$ with output space $H\otimes H$
broadcasts both states. Write $\tau_s=\Phi(\rho_s)$ for $s=0,1$. Let $E_b$ be the rank-one
projections onto the vectors of an orthonormal eigenbasis of $M(\rho_0,\rho_1)$, with
$1\le b\le n$, and let $I$ be the identity on $H$.

There are unitaries $U,V$ on $H\otimes H$ and nonnegative real numbers $\alpha_b,\beta_b$
such that, for every $b$,

$$
\begin{aligned}
U\tau_0^{1/2}(I\otimes E_b)&=\alpha_b\tau_1^{1/2}(I\otimes E_b),\\
V\tau_0^{1/2}(E_b\otimes I)&=\beta_b\tau_1^{1/2}(E_b\otimes I).
\end{aligned}
$$

Both unitaries satisfy the polar decomposition condition

$$
U\tau_0^{1/2}\tau_1^{1/2}=V\tau_0^{1/2}\tau_1^{1/2}
=(\tau_1^{1/2}\tau_0\tau_1^{1/2})^{1/2}.
$$

All square roots are positive semidefinite. Neither output is required to be invertible.

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Broadcasting by a quantum channel](broadcasting.md)
- [Unitary evolution and elementary gates](../unitary-evolution-and-elementary-gates.md)
- [Operator for the fidelity measurement](fidelity-operator.md)
- [Positive-operator-valued measurements and the Born rule](../../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)
- [Square root by the continuous functional calculus](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/sqrt.md)

## Proof depends on

- [An optimal projective measurement for fidelity](optimal-measurement.md)
- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)
- [Broadcasting preserves fidelity](../broadcasting-preserves-fidelity.md)
- [Equality in the measurement bound for fidelity](../measurement-fidelity-equality.md)
- [Left partial trace is adjoint to identity amplification](../../../LinearAlgebra/linear-maps-and-duality/partial-trace/trace-partial-trace-left-mul.md)
- [Right partial trace is adjoint to identity amplification](../../../LinearAlgebra/linear-maps-and-duality/partial-trace/trace-partial-trace-right-mul.md)
- [Polar decomposition of a complex square matrix](../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/polar-decomposition/polar-decomposition-theorem/exists-unitary-group-pos-semidef.md)

## Sources

- H. Barnum, C. M. Caves, C. A. Fuchs, R. Jozsa and B. Schumacher, *Noncommuting mixed states
  cannot be broadcast*, Physical Review Letters 76 (1996), 2818–2821. Version read:
  [arXiv:quant-ph/9511010v1](https://arxiv.org/abs/quant-ph/9511010v1), pp. 5–8, Eqs. (7)–(13),
  (16)–(17) and (19)–(21), including the discussion immediately after Eq. (21).
