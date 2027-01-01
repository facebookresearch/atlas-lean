# An optimal projective measurement for fidelity

Let $\rho_0,\rho_1$ be invertible density operators on a complex Hilbert space $H$ of finite
positive dimension $n$. The operator $M=M(\rho_0,\rho_1)$ is positive definite. For an
orthonormal eigenbasis $(e_b)_{b=1}^n$ of $M$, let $E_b=|e_b\rangle\langle e_b|$ be the
projection onto the line spanned by $e_b$. This projective measurement attains the root
fidelity $F$:

$$
\sum_{b=1}^n\sqrt{\operatorname{Tr}(\rho_0E_b)\operatorname{Tr}(\rho_1E_b)}
=F(\rho_0,\rho_1).
$$

## Depends on

- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Operator for the fidelity measurement](fidelity-operator.md)
- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)
- [Positive-operator-valued measurements and the Born rule](../../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Proof depends on

- [Equality in the measurement bound for fidelity](../measurement-fidelity-equality.md)
- [Unitary evolution and elementary gates](../unitary-evolution-and-elementary-gates.md)
- [Polar decomposition of a complex square matrix](../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/polar-decomposition/polar-decomposition-theorem/exists-unitary-group-pos-semidef.md)
- [Spectral theorem for normal matrices](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md)
- [Square root by the continuous functional calculus](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/sqrt.md)

## Sources

- H. Barnum, C. M. Caves, C. A. Fuchs, R. Jozsa and B. Schumacher, *Noncommuting mixed states
  cannot be broadcast*, Physical Review Letters 76 (1996), 2818–2821. Version read:
  [arXiv:quant-ph/9511010v1](https://arxiv.org/abs/quant-ph/9511010v1), pp. 4–6, Eqs. (4)–(11),
  the eigenbasis construction after Eq. (11) and the invertibility observation at the top of p. 6.
