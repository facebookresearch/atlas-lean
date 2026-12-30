# Distinguishable generators for broadcastable states

Let $H$ be a nonzero finite-dimensional complex Hilbert space. Suppose one quantum channel from
operators on $H$ to operators on $H\otimes H$ broadcasts every member of a nonempty set
$\Gamma$ of density operators on $H$. No invertibility assumption is made.

For some integer $m\ge 1$ there are pairwise commuting density operators $\sigma_1,\ldots,\sigma_m$
on $H$ and a measurement with positive semidefinite effects $E_1,\ldots,E_m$ summing to the
identity on $H$ such that, for $1\le i,j\le m$,

$$
\operatorname{Tr}(E_i\sigma_j)=\begin{cases}1&i=j,\\0&i\ne j.\end{cases}
$$

Every $\rho\in\Gamma$ has the form $\rho=\sum_{j=1}^m p_j\sigma_j$ with real $p_j\ge 0$ and
$\sum_{j=1}^m p_j=1$. The probabilities may depend on $\rho$, but the states $\sigma_j$ and
the measurement do not.

## Expansion

Theorem 3 and its quantum corollary need separate prerequisites for the symmetrized
broadcasting map, the maximal tensor product of the compressed state space, cloning its
extreme states, the joint distinguishability criterion of Theorem 1, lifting a measurement
along a compression, and commutativity of perfectly distinguishable quantum states.

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Broadcasting by a quantum channel](broadcasting.md)
- [Positive-operator-valued measurements and the Born rule](../../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Proof depends on

- [Compression onto the fixed states](fixed-state-compression.md)

## Sources

- H. Barnum, J. Barrett, M. Leifer and A. Wilce, *A Generalized No-Broadcasting Theorem*,
  Physical Review Letters 99 (2007), 240501. Version read:
  [arXiv:0707.0620v1](https://arxiv.org/abs/0707.0620v1), pp. 1–2, broadcasting and quantum
  measurements; p. 3, joint distinguishability, Theorems 1 and 3 and Lemma 1; pp. 3–4,
  proof of Theorem 3 and quantum no-broadcasting corollary.
