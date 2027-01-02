# Broadcasting criterion for two density operators

Let $A$ and $B$ be copies of a nonzero finite-dimensional complex Hilbert space and let
$\rho_0,\rho_1$ be density operators on $A$. They need not be distinct or invertible.

There exist a nonzero finite-dimensional complex Hilbert space $C$, a blank state $\Sigma$
on $B$, an environment state $\Upsilon$ on $C$ and a unitary $U$ on $A\otimes B\otimes C$
that broadcast both inputs if and only if $\rho_0\rho_1=\rho_1\rho_0$. Explicitly, the same
$C,\Sigma,\Upsilon,U$ must give, for each $s\in\{0,1\}$,

$$
\tau_s=\operatorname{Tr}_C\!\left(U(\rho_s\otimes\Sigma\otimes\Upsilon)U^*\right),
\qquad \operatorname{Tr}_B\tau_s=\operatorname{Tr}_A\tau_s=\rho_s.
$$

## Depends on

- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Unitary evolution and elementary gates](../unitary-evolution-and-elementary-gates.md)
- [Partial trace over the first factor](../../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-left.md)
- [Partial trace over the second factor](../../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-right.md)
- [Broadcasting by a quantum channel](broadcasting.md)
- [Quantum channel](../../quantum-operations/quantum-channel.md)

## Proof depends on

- [Channel dilation with a blank and an environment](blank-environment-dilation.md)
- [Commuting density operators can be broadcast](../commuting-states-can-be-broadcast.md)
- [Invertible broadcastable states commute](invertible-converse.md)
- [Distinguishable generators for broadcastable states](distinguishable-generators.md)

## Sources

- H. Barnum, C. M. Caves, C. A. Fuchs, R. Jozsa and B. Schumacher, *Noncommuting mixed states
  cannot be broadcast*, Physical Review Letters 76 (1996), 2818–2821. Version read:
  [arXiv:quant-ph/9511010v1](https://arxiv.org/abs/quant-ph/9511010v1), pp. 2–3, Eqs. (1)–(3)
  and the criteria following Eq. (2); pp. 6–7, Eqs. (12)–(17); pp. 8–10, Eqs. (19)–(31)
  for the converse with invertible inputs.
- H. Barnum, J. Barrett, M. Leifer and A. Wilce, *A Generalized No-Broadcasting Theorem*,
  Physical Review Letters 99 (2007), 240501. Version read:
  [arXiv:0707.0620v1](https://arxiv.org/abs/0707.0620v1), p. 1, second paragraph, and
  pp. 3–4, Theorem 3 and the quantum corollary, including singular inputs.
