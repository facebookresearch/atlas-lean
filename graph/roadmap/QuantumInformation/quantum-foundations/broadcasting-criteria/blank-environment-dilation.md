# Channel dilation with a blank and an environment

Let $A$ and $B$ be copies of a nonzero finite-dimensional complex Hilbert space. Write
$\mathcal L(X)$ for the linear operators on a space $X$. Let
$\Phi:\mathcal L(A)\to\mathcal L(A\otimes B)$ be complex-linear.

Then $\Phi$ is a quantum channel (completely positive and trace preserving) if and only if
there exist a nonzero finite-dimensional complex Hilbert space $C$, a blank density operator
$\Sigma$ on $B$, an environment density operator $\Upsilon$ on $C$ and a unitary $U$ on
$A\otimes B\otimes C$ such that, for every density operator $\rho$ on $A$,

$$
\Phi(\rho)=\operatorname{Tr}_C\!\left(U(\rho\otimes\Sigma\otimes\Upsilon)U^*\right).
$$

The initial states of $B$ and $C$ are separate and fixed independently of $\rho$. Only $C$
is traced out; both $A$ and $B$ are output systems.

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Unitary evolution and elementary gates](../unitary-evolution-and-elementary-gates.md)
- [Partial trace over the second factor](../../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-right.md)

## Proof depends on

- [Finite Kraus representation for complex matrix maps](../../../Analysis/operator-algebras/completely-positive-maps-and-kraus-families/choi-theorem/exists-kraus.md)
- [Finite-family completely positive map](../../../Analysis/operator-algebras/completely-positive-maps-and-kraus-families/kraus/kraus.md)
- [Isometric dilation from Kraus operators](kraus-isometry.md)
- [Exists unitary mul eq of isometry](../../../LinearAlgebra/matrix-algebra/unitary-between/exists-unitary-mul-eq-of-isometry.md)
- [Characterization of the partial trace by the product rule](../../../LinearAlgebra/linear-maps-and-duality/partial-trace/remaining-clauses-of-partial-trace-and-reduced-states.md)
- [Unitary realization on a fixed system](unitary-realization.md)

## Sources

- F. Buscemi, G. M. D’Ariano and M. F. Sacchi, *Physical realizations of quantum operations*,
  Physical Review A 68 (2003), 042113. Version read:
  [arXiv:quant-ph/0305180v2](https://arxiv.org/abs/quant-ph/0305180v2), §II, p. 2,
  Eqs. (2)–(3); §III, p. 3, Theorem 1 (trace-preserving case); §III.B, pp. 4–5, Theorem 2,
  Eqs. (25)–(27) and (29)–(31). Register notation here, up to factor order: input $H=A$,
  output $K=A\otimes B$, discarded space $L=C$, preparation space $R=B\otimes C$ with a
  product basis for the fixed preparation vector.
- H. Barnum, C. M. Caves, C. A. Fuchs, R. Jozsa and B. Schumacher, *Noncommuting mixed states
  cannot be broadcast*, Physical Review Letters 76 (1996), 2818–2821. Version read:
  [arXiv:quant-ph/9511010v1](https://arxiv.org/abs/quant-ph/9511010v1), pp. 2–3, setup before
  Eq. (1) and Eq. (2) with the separate standard states of $B$ and $C$.
- J. Preskill, *Lecture Notes for Ph219/CS219: Quantum Information*, Caltech,
  [Chapter 3, October 2018 update](https://www.preskill.caltech.edu/ph219/chap3_15.pdf),
  §3.2.1, pp. 11–12, for a fixed system; §§3.3.1–3.3.2, pp. 21–22, Eqs. (3.75) and (3.80),
  for the isometric realization.
