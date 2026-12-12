# Bias-tailored hypergraph-product and lifted-product quantum LDPC codes

Bias-tailored quantum LDPC codes apply a bipartite Hadamard Clifford deformation—generalizing the $XZZX$ toric code—to hypergraph-product or lifted-product CSS codes, preserving stabilizer check weight and encoding rate while aligning stabilizer syndromes with biased Pauli noise.

Let $H_1 \in \mathbb{F}_2^{m_1 \times n_1}$ and $H_2 \in \mathbb{F}_2^{m_2 \times n_2}$ be sparse classical parity-check matrices (or protographs over the ring of circulants $\mathbb{F}_2[\mathbb{Z}_L]$) with bounded row and column weights. Let $\operatorname{HGP}(H_1, H_2)$ be the hypergraph-product CSS code on the $(n_1 n_2)$-qubit left block $Q_L$ and the $(m_1 m_2)$-qubit right block $Q_R$.

**(1) $XZZX$-type Clifford deformation of hypergraph-product codes.** (Roffe et al. 2023, Section 4.3, Eq. (26).) Applying a single-qubit Hadamard gate $H$ to every physical qubit in the right block $Q_R$ (while leaving the left block $Q_L$ untouched) yields the *bias-tailored hypergraph-product code* $\operatorname{HGP}_{XZ}(H_1, H_2)$, whose symplectic check matrix $(H_X' \mid H_Z')$ swaps the $X$ and $Z$ blocks on $Q_R$:

$$
H_X' = \begin{pmatrix} H_1 \otimes I_{n_2} & 0 \\ 0 & H_1^T \otimes I_{m_2} \end{pmatrix}, \qquad H_Z' = \begin{pmatrix} 0 & I_{m_1} \otimes H_2^T \\ I_{n_1} \otimes H_2 & 0 \end{pmatrix}.
$$

Each stabilizer generator thus acts as $X$ on one qubit block and $Z$ on the other, generalizing the $XZZX$ toric code, which is the special case where $H_1, H_2$ are closed-loop repetition codes (Roffe et al. 2023, Section 4.3).

**(2) Bias-tailored lifted-product codes.** Applying the identical blockwise Hadamard deformation on the second qubit block of a Panteleev–Kalachev lifted-product code $\operatorname{LP}(A, B)$ over $\mathbb{F}_2[\mathbb{Z}_L]$ preserves both the bounded stabilizer check weight and the encoding rate $k / n$ of the underlying lifted-product family, while tailoring the $Z$-error syndrome map to biased-noise BP+OSD decoding.

## Depends on

- [Clifford-deformed stabilizer codes](clifford-deformed-stabilizer-codes.md)
- [Hypergraph product of classical codes](../homological-quantum-ldpc-codes/hypergraph-product-of-classical-codes.md)
- [Lifted product codes over group algebras](../homological-quantum-ldpc-codes/lifted-product-codes-over-group-algebras.md)
- [Quantum expander codes](../decoding-and-thresholds-for-surface-and-ldpc-codes/quantum-expander-codes.md)

## Proof depends on

- [Clifford-deformed stabilizer codes](clifford-deformed-stabilizer-codes.md)
- [Quantum expander codes](../decoding-and-thresholds-for-surface-and-ldpc-codes/quantum-expander-codes.md)

## Sources

- J. Roffe, L. Z. Cohen, A. O. Quintavalle, D. Chandra and E. T. Campbell, *Bias-tailored quantum LDPC codes*, Quantum 7 (2023), 1005 (`arXiv:2202.01702`), Sections 4.1–4.3, Eq. (26). [https://doi.org/10.22331/q-2023-05-15-1005](https://doi.org/10.22331/q-2023-05-15-1005)
