# Canonical form and Schmidt spectrum of matrix product states

Every normalized open-boundary state $|\psi\rangle \in (\mathbb{C}^d)^{\otimes N}$ admits a canonical MPS form with isometric left/right tensors and positive diagonal bond matrices $\Lambda_k$ holding the exact nonzero Schmidt coefficients across every contiguous cut $\{1,\dots,k\} | \{k+1,\dots,N\}$.

Let $N \ge 2$, $d \ge 2$, and let $|\psi\rangle \in (\mathbb{C}^d)^{\otimes N}$ be a unit vector with Schmidt rank $r_k \ge 1$ across each contiguous bipartition $\{1, \dots, k\} | \{k+1, \dots, N\}$ ($1 \le k \le N - 1$).

(Vidal 2003; Perez-Garcia–Verstraete–Wolf–Cirac 2007, Theorem 1) There exist positive diagonal matrices $\Lambda_k \in M_{r_k}(\mathbb{R})$ ($1 \le k \le N-1$, with $\operatorname{Tr}(\Lambda_k^2) = 1$) and matrices $\Gamma_k^{[i]} \in M_{r_{k-1} \times r_k}(\mathbb{C})$ ($r_0 = r_N = 1$) such that setting $L_k^{[i]} = \Lambda_{k-1} \Gamma_k^{[i]}$ and $R_k^{[i]} = \Gamma_k^{[i]} \Lambda_k$ (with $\Lambda_0 = \Lambda_N = (1)$):

**(1) Exact representation.** $|\psi\rangle = \sum_{i_1, \dots, i_N} \Gamma_1^{[i_1]} \Lambda_1 \Gamma_2^{[i_2]} \cdots \Lambda_{N-1} \Gamma_N^{[i_N]} |i_1 \cdots i_N\rangle$.

**(2) Left and right isometry conditions.** For every site $k \in \{1, \dots, N\}$,

$$
\sum_{i=1}^{d} \bigl(L_k^{[i]}\bigr)^\dagger L_k^{[i]} = I_{r_k}, \qquad \sum_{i=1}^{d} R_k^{[i]} \bigl(R_k^{[i]}\bigr)^\dagger = I_{r_{k-1}}.
$$

**(3) Exact Schmidt spectrum.** For every cut $k \in \{1, \dots, N-1\}$, the diagonal entries of $\Lambda_k$ are the exact nonzero Schmidt coefficients of $|\psi\rangle$ across $\{1, \dots, k\} | \{k+1, \dots, N\}$, and the left and right reduced density operators, restricted to their supports, are unitarily equivalent to $\Lambda_k^2$ (equivalently, their nonzero eigenvalues, with multiplicities, are the diagonal entries of $\Lambda_k^2$).

## Proof sketch

Proceed by $N - 1$ successive singular value decompositions sweeping from left to right. At step $1$, reshape the amplitude tensor $\psi_{i_1, (i_2 \cdots i_N)}$ as a $d \times d^{N-1}$ matrix and compute its thin SVD $U_1 \Lambda_1 V_1^\dagger$ of rank $r_1$, defining $L_1^{[i_1]}$ as the $i_1$-th row of $U_1$ (satisfying $\sum_{i_1} (L_1^{[i_1]})^\dagger L_1^{[i_1]} = I_{r_1}$). Inductively reshape the right factor $(\Lambda_{k-1} V_{k-1}^\dagger)_{(\alpha, i_k), (i_{k+1}\cdots i_N)}$ as an $(r_{k-1} d) \times d^{N-k}$ matrix and take its thin SVD $U_k \Lambda_k V_k^\dagger$, defining $L_k^{[i_k]}$ from the $i_k$-th block of $U_k$ (so $\sum_i (L_k^{[i]})^\dagger L_k^{[i]} = I_{r_k}$) and $\Gamma_k^{[i]} = \Lambda_{k-1}^{-1} L_k^{[i]}$ (well-defined because $\Lambda_{k-1} > 0$ has strictly positive diagonal entries). Orthogonality of $U_k$ and $V_k$ guarantees both isometric gauge relations and that $\Lambda_k$ holds the exact Schmidt spectrum at cut $k$.

## Depends on

- [Matrix product state (MPS) and bond dimension](matrix-product-state-and-bond-dimension.md)
- [Schmidt decomposition](../../quantum-foundations/schmidt-decomposition.md)

## Proof depends on

- [Schmidt decomposition](../../quantum-foundations/schmidt-decomposition.md)

## Sources

- G. Vidal, *Efficient classical simulation of slightly entangled quantum computations*, Phys. Rev. Lett. 91 (2003), 147902, equations (5)–(11). <https://doi.org/10.1103/PhysRevLett.91.147902>
- D. Perez-Garcia, F. Verstraete, M. M. Wolf and J. I. Cirac, *Matrix product state representations*, Quantum Inf. Comput. 7 (2007), 401–430, Theorem 1. <https://doi.org/10.26421/QIC7.5-6-1>
