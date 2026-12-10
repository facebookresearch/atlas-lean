# Matrix product state (MPS) and bond dimension

A matrix product state (MPS) on an $N$-site chain $(\mathbb{C}^d)^{\otimes N}$ with bond dimension $D \ge 1$ represents amplitudes as matrix products $\operatorname{Tr}(A_1^{[i_1]} \cdots A_N^{[i_N]})$ (periodic boundary conditions) or scalar contractions $A_1^{[i_1]} \cdots A_N^{[i_N]}$ (open boundary conditions); every state in $(\mathbb{C}^d)^{\otimes N}$ is an exact MPS for $D \le d^{\lfloor N/2 \rfloor}$.

Let $N \ge 1$ and $d \ge 2$ be integers, and let $\{|i\rangle\}_{i=1}^{d}$ be an orthonormal local basis of $\mathbb{C}^d$.

**(1) Open-boundary MPS.** Given bond dimensions $D_0 = 1, D_1, \dots, D_{N-1} \ge 1, D_N = 1$ with maximum bond dimension $D = \max_k D_k$ and complex matrices $A_k^{[i]} \in M_{D_{k-1} \times D_k}(\mathbb{C})$ ($1 \le k \le N$, $1 \le i \le d$), the associated *open-boundary matrix product state* is

$$
|\psi\rangle = \sum_{i_1, \dots, i_N = 1}^{d} \bigl(A_1^{[i_1]} A_2^{[i_2]} \cdots A_N^{[i_N]}\bigr)\, |i_1 i_2 \cdots i_N\rangle \in (\mathbb{C}^d)^{\otimes N}.
$$

**(2) Periodic-boundary and translation-invariant MPS.** Given $D \ge 1$ and square matrices $A_k^{[i]} \in M_D(\mathbb{C})$ ($1 \le k \le N$), the *periodic-boundary MPS* is

$$
|\psi\rangle = \sum_{i_1, \dots, i_N = 1}^{d} \operatorname{Tr}\bigl(A_1^{[i_1]} A_2^{[i_2]} \cdots A_N^{[i_N]}\bigr)\, |i_1 i_2 \cdots i_N\rangle.
$$

When $A_k^{[i]} = A^{[i]}$ is independent of site $k$, $|\psi\rangle$ is *translation-invariant* with $O(d D^2)$ parameters, independent of $N$ (compared with $d^N$ general amplitudes). Every state in $(\mathbb{C}^d)^{\otimes N}$ admits an exact open-boundary MPS representation with $D_k \le \min(d^k, d^{N-k}) \le d^{\lfloor N/2 \rfloor}$.

## Depends on

- [Density matrices, pure states and reduced states](../density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on

- [Schmidt decomposition](../../quantum-foundations/schmidt-decomposition.md)

## Sources

- D. Perez-Garcia, F. Verstraete, M. M. Wolf and J. I. Cirac, *Matrix product state representations*, Quantum Inf. Comput. 7 (2007), 401–430, Section 2. <https://doi.org/10.26421/QIC7.5-6-1>
- J. I. Cirac, D. Perez-Garcia, N. Schuch and F. Verstraete, *Matrix product states and projected entangled pair states: concepts, symmetries, theorems*, Rev. Mod. Phys. 93 (2021), 045003, Section II.A. <https://doi.org/10.1103/RevModPhys.93.045003>
