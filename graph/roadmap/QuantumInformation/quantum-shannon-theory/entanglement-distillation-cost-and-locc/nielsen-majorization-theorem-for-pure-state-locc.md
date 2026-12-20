# Nielsen's majorization theorem for pure-state LOCC transformations

A bipartite pure state $|\psi\rangle \in \mathcal{H}_A \otimes \mathcal{H}_B$ can be transformed deterministically into another pure state $|\phi\rangle$ by LOCC if and only if the vector $\lambda(\psi)$ of squared Schmidt coefficients of $|\psi\rangle$ is majorized by $\lambda(\phi)$: $\lambda(\psi) \prec \lambda(\phi)$.

Let $\mathcal{H}_A, \mathcal{H}_B$ be finite-dimensional complex Hilbert spaces of positive dimensions $d_A, d_B \ge 1$ and set $d = \min(d_A, d_B)$. For any unit vector $|\psi\rangle \in \mathcal{H}_A \otimes \mathcal{H}_B$, let $\lambda^\downarrow(\psi) = (\lambda_1^\downarrow(\psi), \dots, \lambda_d^\downarrow(\psi))$ denote the nonzero eigenvalues of the reduced state $\rho_A^\psi = \operatorname{Tr}_B(|\psi\rangle\langle\psi|)$ (the squared Schmidt coefficients, at most $d$ of them) sorted in nonincreasing order and padded with zeros to length $d$.

(Nielsen 1999, Theorem 1; Nielsen–Chuang 2010, Theorem 12.15; Watrous 2018, Section 6.2.1, Theorem 6.33) A deterministic LOCC protocol converts $|\psi\rangle\langle\psi|$ to $|\phi\rangle\langle\phi|$ (in fact via a one-way protocol in $\mathrm{LOCC}_1$) if and only if $\lambda(\psi) \prec \lambda(\phi)$, meaning

$$
\sum_{j=1}^{k} \lambda_j^\downarrow(\psi) \le \sum_{j=1}^{k} \lambda_j^\downarrow(\phi) \qquad \text{for all } k = 1, \dots, d - 1
$$

(with equality $\sum_{j=1}^d \lambda_j^\downarrow(\psi) = \sum_{j=1}^d \lambda_j^\downarrow(\phi) = 1$). In particular, the maximally entangled state $|\Phi_d\rangle$ (with uniform spectrum $(1/d, \dots, 1/d)$) is majorized by every pure state and can therefore be converted deterministically into any $|\phi\rangle$, whereas for $d \ge 3$ there exist incomparable pure states that cannot be converted into one another in either direction.

## Proof sketch

For necessity, by Lo–Popescu's reduction every pure-to-pure LOCC transformation can be achieved by a single measurement $\{M_k\}$ on Alice followed by unitaries $U_k$ on Bob such that $(M_k \otimes U_k)|\psi\rangle = \sqrt{p_k}|\phi\rangle$. Tracing out $B$ yields $M_k \rho_A^\psi M_k^* = p_k \rho_A^\phi$; polar decomposition writes $M_k (\rho_A^\psi)^{1/2} = \sqrt{p_k} V_k (\rho_A^\phi)^{1/2}$, and summing $M_k^* M_k = I_A$ gives $\rho_A^\psi = \sum_k p_k W_k \rho_A^\phi W_k^*$ for unitaries $W_k$, implying $\lambda(\psi) \prec \lambda(\phi)$ by Uhlmann's / Ky Fan's characterization of majorization. For sufficiency, if $\lambda(\psi) \prec \lambda(\phi)$, Birkhoff–von Neumann / Horn's lemma produces a finite convex combination of unitaries $\rho_A^\psi = \sum_k p_k W_k \rho_A^\phi W_k^*$; defining $M_k = \sqrt{p_k} (\rho_A^\phi)^{1/2} W_k^* (\rho_A^\psi)^{-1/2}$ (via Moore–Penrose pseudoinverse on $\operatorname{supp}(\rho_A^\psi)$) yields a valid Alice measurement followed by Bob's local unitaries that maps $|\psi\rangle$ to $|\phi\rangle$.

## Depends on

- [Local operations and classical communication (LOCC) and separable operations](local-operations-and-classical-communication-locc.md)
- [Schmidt decomposition](../../quantum-foundations/schmidt-decomposition.md)
- [Majorization is mixing of permutations](../../../LinearAlgebra/positive-definite-matrices/trace-and-eigenvalue-inequalities/majorization/majorize-iff-exists-sum-perm.md)

## Proof depends on

- [Uhlmann's majorization theorem](../../../LinearAlgebra/positive-definite-matrices/trace-and-eigenvalue-inequalities/majorization/majorize-iff-exists-sum-smul-unitary-con.md)
- [Schmidt decomposition](../../quantum-foundations/schmidt-decomposition.md)
- [Purification and unitary equivalence of purifications](../../quantum-foundations/purification-and-unitary-equivalence-of-purifications.md)
- [Majorization is mixing of permutations](../../../LinearAlgebra/positive-definite-matrices/trace-and-eigenvalue-inequalities/majorization/majorize-iff-exists-sum-perm.md)

## Sources

- M. A. Nielsen, *Conditions for a class of entanglement transformations*, Phys. Rev. Lett. 83 (1999), 436–439, Theorem 1. <https://doi.org/10.1103/PhysRevLett.83.436>
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information* (10th anniversary ed.), Cambridge University Press, 2010, Theorem 12.15.
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Section 6.2.1, Theorem 6.33. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
