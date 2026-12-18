# Convex-roof characterization of quantum Fisher information for rank-2 states

For a rank-2 state and an observable with zero diagonal in the state's eigenbasis, the quantum Fisher information is four times the convex roof of the variance.

Let $\rho$ be a density matrix of rank $2$ and let $A$ be a Hermitian operator whose diagonal elements in an eigenbasis of $\rho$ are zero.

(Tóth–Petz 2013, Theorem 2) The quantum Fisher information satisfies

$$
F_Q[\rho, A] = 4 \inf_{\{p_k, |\Psi_k\rangle\}} \sum_k p_k (\Delta A)^2_{\Psi_k},
$$

where the infimum ranges over all decompositions $\rho = \sum_k p_k |\Psi_k\rangle\langle\Psi_k|$ and $(\Delta A)^2_{\Psi_k}$ is the variance of $A$ in $|\Psi_k\rangle$.

## Remarks

The source's claims beyond the statement above. Tóth and Petz conjecture that, for density matrices of every rank and every observable $A$, the quantum Fisher information equals four times the variance's convex roof (Section I, Conjecture 1).

## Proof sketch

Convexity of the quantum Fisher information gives $F_Q[\rho, A] \le 4\sum_k p_k (\Delta A)^2_{\Psi_k}$ for every decomposition. For equality in the rank-2 case, Tóth and Petz show that the quantum Fisher information is the largest generalized quantum Fisher information there, which attains the convex roof (Section III).

## Depends on

- [Symmetric logarithmic derivative and quantum Fisher information](symmetric-logarithmic-derivative-and-quantum-fisher-information.md)
- [Quantum Fisher information of a pure unitary family](quantum-fisher-information-of-a-pure-unitary-family.md)

## Proof depends on

- [Convexity of quantum Fisher information](convexity-of-quantum-fisher-information.md)
- [Quantum Fisher information of a pure unitary family](quantum-fisher-information-of-a-pure-unitary-family.md)

## Sources

- G. Tóth and D. Petz, *Extremal properties of the variance and the quantum Fisher information*, Phys. Rev. A 87 (2013), 032324, Section I, Theorem 2 and Conjecture 1, and Section III, proof of Theorem 2. <https://doi.org/10.1103/PhysRevA.87.032324>
- G. Tóth and I. Apellaniz, *Quantum metrology from a quantum information science perspective*, J. Phys. A: Math. Theor. 47 (2014), 424006, Section 4.2, item (iv) (numbered as in arXiv:1405.4878v4). <https://doi.org/10.1088/1751-8113/47/42/424006>
