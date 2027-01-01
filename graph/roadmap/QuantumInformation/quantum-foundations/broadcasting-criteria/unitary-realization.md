# Unitary realization on a fixed system

Let $X$ be a nonzero finite-dimensional complex Hilbert space. Let $\Lambda$ be a quantum
channel from operators on $X$ to operators on the **same** space $X$. There are a
finite-dimensional environment $E$, a unit vector $e_0\in E$ and a unitary $U$ on
$X\otimes E$ such that for every density operator $\rho$ on $X$,

$$
\Lambda(\rho)=\operatorname{Tr}_E\!\left(U(\rho\otimes |e_0\rangle\langle e_0|)U^*\right).
$$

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

## Sources

- J. Preskill, *Lecture Notes for Ph219/CS219: Quantum Information*, Caltech,
  [Chapter 3, October 2018 update](https://www.preskill.caltech.edu/ph219/chap3_15.pdf),
  §3.1.2, p. 9, Eqs. (3.23)–(3.25); §3.2.1, pp. 11–12, Eq. (3.32) and the converse
  construction before Eq. (3.33); §§3.3–3.3.2, pp. 20–22, Eqs. (3.75) and (3.80).
