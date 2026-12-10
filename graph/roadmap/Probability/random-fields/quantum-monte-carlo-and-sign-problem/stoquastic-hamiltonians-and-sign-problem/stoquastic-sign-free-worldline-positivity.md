# Sign-free worldline positivity for stoquastic Hamiltonians

For any termwise stoquastic Hamiltonian, every slice matrix element in the Suzuki–Trotter path-integral expansion and every operator-string weight in the shifted stochastic series expansion is real and nonnegative, eliminating the QMC sign problem completely.

Let $H = \sum_{a=1}^K H_a$ be a termwise stoquastic Hamiltonian on a finite-dimensional Hilbert space $\mathcal{H}$ with respect to an orthonormal basis $\mathcal{B} = \{|z\rangle : z \in \Omega\}$, and fix $\beta > 0$.

1. (Suzuki–Trotter PIMC positivity) For every Trotter number $M \ge 1$ and every worldline $\mathbf{z} = (z_1, \dots, z_{KM}) \in \Omega^{KM}$, every local slice matrix element satisfies $\langle z' | e^{-(\beta/M) H_a} | z \rangle \ge 0$, so every worldline weight satisfies $w_M(\mathbf{z}) \ge 0$.
2. (SSE positivity) Choosing constants $c_a \ge \max_{z \in \Omega} \langle z | H_a | z \rangle$ and writing $\tilde{H}_a := c_a I - H_a$, every matrix element $\langle z' | \tilde{H}_a | z \rangle$ is nonnegative. Hence every operator-string weight in the SSE expansion of $\operatorname{Tr}(e^{\beta \sum_a \tilde{H}_a}) = e^{\beta \sum_a c_a} Z(\beta)$ is nonnegative.
3. (Unit average sign) In both representations, the absolute-value reference partition function equals the physical partition function ($Z_{\mathrm{bos}}(\beta) = Z(\beta)$) and the QMC average sign is identically $\langle S \rangle = 1$.

## Proof sketch

By the Perron–Frobenius Gibbs positivity lemma applied to each term $H_a$, the exponential $e^{-(\beta/M) H_a}$ is entrywise nonnegative in $\mathcal{B}$, so every product of slice matrix elements along a worldline is nonnegative. Likewise, shifting each diagonal entry by $c_a$ makes $\tilde{H}_a = c_a I - H_a$ entrywise nonnegative because off-diagonal entries of $-H_a$ are nonnegative by stoquasticity, so every product of entries in an SSE operator string is nonnegative and equals its own absolute value.

## Depends on

- [Perron–Frobenius nonnegativity of stoquastic ground states](stoquastic-perron-frobenius-ground-state.md)
- [Suzuki–Trotter path-integral QMC worldline mapping](../qmc-worldline-and-projector-algorithms/suzuki-trotter-path-integral-worldline-mapping.md)
- [Stochastic series expansion (SSE) representation](../qmc-worldline-and-projector-algorithms/stochastic-series-expansion-representation.md)

## Proof depends on

- [Perron–Frobenius nonnegativity of stoquastic ground states](stoquastic-perron-frobenius-ground-state.md)
- [Suzuki–Trotter path-integral QMC worldline mapping](../qmc-worldline-and-projector-algorithms/suzuki-trotter-path-integral-worldline-mapping.md)
- [Stochastic series expansion (SSE) representation](../qmc-worldline-and-projector-algorithms/stochastic-series-expansion-representation.md)

## Sources

- S. Bravyi, D. P. DiVincenzo, R. I. Oliveira, and B. M. Terhal, *The complexity of stoquastic local Hamiltonian problems*, Quantum Information & Computation 8(5) (2008), 361–385, §2, [QIC](https://dl.acm.org/doi/10.5555/2011772.2011773).
- M. Troyer and U.-J. Wiese, *Computational complexity and fundamental limitations to fermionic quantum Monte Carlo simulations*, Physical Review Letters 94(17) (2005), 170201, [DOI:10.1103/PhysRevLett.94.170201](https://doi.org/10.1103/PhysRevLett.94.170201).
