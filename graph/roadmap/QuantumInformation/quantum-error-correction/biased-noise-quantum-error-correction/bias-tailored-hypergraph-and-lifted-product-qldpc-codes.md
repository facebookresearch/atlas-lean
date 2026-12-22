# Bias-tailored hypergraph-product and lifted-product quantum LDPC codes

Bias-tailored quantum LDPC codes apply a blockwise Hadamard Clifford deformation to the second qubit block of a hypergraph-product or lifted-product CSS code, preserving bounded stabilizer check weight and encoding rate while aligning stabilizer syndromes with biased Pauli noise.

**(1) Binary bias-tailored hypergraph-product codes.** (Roffe et al. 2023, Section 4.3, Eq. (26).) Let $H_1 \in \mathbb{F}_2^{m_1 \times n_1}$ and $H_2 \in \mathbb{F}_2^{m_2 \times n_2}$ be sparse binary classical parity-check matrices with bounded row and column weights. The hypergraph-product CSS code $\operatorname{HGP}(H_1, H_2)$ acts on $n = n_1 n_2 + m_1 m_2$ physical qubits partitioned into a left block $Q_L$ of $n_1 n_2$ qubits and a right block $Q_R$ of $m_1 m_2$ qubits. Applying a single-qubit Hadamard gate $H$ to every qubit in $Q_R$ (leaving $Q_L$ unchanged) yields the *bias-tailored hypergraph-product code* $\operatorname{HGP}_{XZ}(H_1, H_2)$, whose symplectic check matrix $(H_X' \mid H_Z')$ swaps the $X$ and $Z$ blocks on $Q_R$:

$$
H_X' = \begin{pmatrix} H_1 \otimes I_{n_2} & 0 \\ 0 & H_1^T \otimes I_{m_2} \end{pmatrix}, \qquad H_Z' = \begin{pmatrix} 0 & I_{m_1} \otimes H_2^T \\ I_{n_1} \otimes H_2 & 0 \end{pmatrix}.
$$

Each stabilizer generator acts as $X$ on one qubit block and $Z$ on the other, generalizing the $XZZX$ toric code (recovered when $H_1, H_2$ are cyclic repetition check matrices; Roffe et al. 2023, Section 4.3).

**(2) Bias-tailored lifted-product codes.** (Roffe et al. 2023, Section 4.6, Eq. (34).) Replacing binary seed matrices by protographs $A_1 \in \mathbb{A}_L^{m_1' \times n_1'}$ and $A_2 \in \mathbb{A}_L^{m_2' \times n_2'}$ over the ring $\mathbb{A}_L \cong \mathbb{F}_2[\mathbb{Z}_L]$ of $L \times L$ binary circulant matrices yields a lifted-product CSS code $\operatorname{LP}(A_1, A_2)$ whose binary representation acts on $L(n_1' n_2' + m_1' m_2')$ physical qubits partitioned into a left block of $L n_1' n_2'$ qubits and a right block of $L m_1' m_2'$ qubits (each lifted block carries the lift factor $L$, unlike the unlifted binary counts $n_1 n_2$ and $m_1 m_2$). Applying Hadamard gates to all $L m_1' m_2'$ qubits of the right block yields the *bias-tailored lifted-product code* (Eq. (34)), preserving bounded check weight and encoding rate $k / n$ while tailoring the $Z$-error syndrome structure to biased-noise BP+OSD decoding.

## Depends on

- [Clifford-deformed stabilizer codes](clifford-deformed-stabilizer-codes.md)
- [Hypergraph product of classical codes](../homological-quantum-ldpc-codes/hypergraph-product-of-classical-codes.md)
- [Lifted product codes over group algebras](../homological-quantum-ldpc-codes/lifted-product-codes-over-group-algebras.md)
- [Quantum expander codes](../decoding-and-thresholds-for-surface-and-ldpc-codes/quantum-expander-codes.md)

## Proof depends on

- [Clifford-deformed stabilizer codes](clifford-deformed-stabilizer-codes.md)
- [Quantum expander codes](../decoding-and-thresholds-for-surface-and-ldpc-codes/quantum-expander-codes.md)

## Sources

- J. Roffe, L. Z. Cohen, A. O. Quintavalle, D. Chandra and E. T. Campbell, *Bias-tailored quantum LDPC codes*, Quantum 7 (2023), 1005 (`arXiv:2202.01702v3`), Section 4.3 (Eq. (26)) and Section 4.6 (Eq. (34)). [https://doi.org/10.22331/q-2023-05-15-1005](https://doi.org/10.22331/q-2023-05-15-1005), [https://arxiv.org/abs/2202.01702v3](https://arxiv.org/abs/2202.01702v3)
