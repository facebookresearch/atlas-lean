# Perron–Frobenius nonnegativity of stoquastic ground states

Every finite-dimensional stoquastic Hamiltonian generates an entrywise nonnegative Gibbs operator $e^{-\beta H}$ and admits a ground state with all amplitudes nonnegative in the computational basis, which is unique and strictly positive when the connectivity graph is connected.

Let $H$ be a finite-dimensional Hermitian operator that is stoquastic with respect to an orthonormal basis $\mathcal{B} = \{|x\rangle : x \in \Omega\}$ ($|\Omega| \ge 1$), and let $E_0$ be its smallest eigenvalue.

1. (Entrywise positivity of the Gibbs operator) For every $\beta > 0$ and all $x, y \in \Omega$, $\langle x | e^{-\beta H} | y \rangle \ge 0$.
2. (Nonnegative ground state) There exists a normalized ground state $|\psi_0\rangle \in \mathcal{H}$ with $H|\psi_0\rangle = E_0 |\psi_0\rangle$ whose amplitudes satisfy $\langle x | \psi_0 \rangle \ge 0$ for all $x \in \Omega$.
3. (Uniqueness and strict positivity under irreducibility) Define the off-diagonal connectivity graph $G_H = (\Omega, \{\{x, y\} : x \ne y, \, \langle x | H | y \rangle < 0\})$. If $G_H$ is connected (so $\Lambda I - H$ is irreducible for $\Lambda > \max_x \langle x | H | x \rangle$), then $E_0$ is a simple (nondegenerate) eigenvalue and the unique ground state up to global phase has strictly positive amplitudes $\langle x | \psi_0 \rangle > 0$ for every $x \in \Omega$.

## Proof sketch

Choose $\Lambda > \max_{x \in \Omega} \langle x | H | x \rangle$ so that $A := \Lambda I - H$ is real symmetric with every entry $A_{xy} \ge 0$ and strictly positive diagonal entries. Then $e^{-\beta H} = e^{-\beta \Lambda} e^{\beta A} = e^{-\beta \Lambda} \sum_{k=0}^\infty \frac{\beta^k}{k!} A^k$ is entrywise nonnegative. Moreover, the ground states of $H$ are precisely the eigenvectors of $A$ with largest eigenvalue $\Lambda - E_0 = \rho(A)$. For any eigenvector $\psi$, replacing $\psi(x)$ by $|\psi(x)|$ preserves $\|\psi\|_2$ and cannot decrease $\langle \psi | A | \psi \rangle$, yielding a nonnegative ground state; when $G_H$ is connected, $A$ is irreducible (and primitive because $A_{xx} > 0$), so the Perron–Frobenius theorem gives uniqueness and strict positivity.

## Depends on

- [Stoquastic and termwise stoquastic Hamiltonians](stoquastic-hamiltonian-definition.md)
- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)
- [Ground energy of a Hermitian matrix](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/ground-energy.md)

## Proof depends on

- [Stoquastic and termwise stoquastic Hamiltonians](stoquastic-hamiltonian-definition.md)
- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)
- [Ground energy of a Hermitian matrix](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/ground-energy.md)

## Sources

- S. Bravyi, D. P. DiVincenzo, R. I. Oliveira, and B. M. Terhal, *The complexity of stoquastic local Hamiltonian problems*, Quantum Information & Computation 8(5) (2008), 361–385, §2, [QIC](https://dl.acm.org/doi/10.5555/2011772.2011773).
- S. Bravyi and B. Terhal, *Complexity of stoquastic frustration-free Hamiltonians*, SIAM Journal on Computing 39(4) (2009), 1462–1485, Lemma 2.1, [DOI:10.1137/08072689X](https://doi.org/10.1137/08072689X).
