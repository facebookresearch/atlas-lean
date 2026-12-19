# Pure-dephasing syndrome decoupling in bias-tailored qLDPC codes

Under pure $Z$-noise, the syndrome map of the bias-tailored hypergraph-product code $\operatorname{HGP}_{XZ}(H_1, H_2)$ splits block-diagonally into $n_2$ independent copies of $H_1$ on $Q_L$ and $m_2$ copies of $H_1^T$ on $Q_R$, permitting componentwise classical syndrome decoding without claiming unconditional factorization of logical-coset probabilities.

Let $\operatorname{HGP}_{XZ}(H_1, H_2)$ be the bias-tailored hypergraph-product code formed from binary parity-check matrices $H_1 \in \mathbb{F}_2^{m_1 \times n_1}$ and $H_2 \in \mathbb{F}_2^{m_2 \times n_2}$ by applying Hadamard gates to the right qubit block $Q_R$.

**(Theorem, Roffe et al. 2023, Section 4.3, Eq. (26), and Section 4.6.)**

**(1) Block-diagonal pure-$Z$ and pure-$X$ syndrome maps.** A pure-$Z$ error vector $e_Z = (e_{Z, L}, e_{Z, R}) \in \mathbb{F}_2^{n_1 n_2} \times \mathbb{F}_2^{m_1 m_2}$ commutes with the $Z$-components of all checks and triggers syndromes determined exclusively by the block-diagonal $X$-component $H_X'$ of the deformed check matrix (Roffe et al. 2023, Section 4.3, Eq. (26)):

$$
s(e_Z) = H_X' e_Z^T = \begin{pmatrix} (H_1 \otimes I_{n_2})\, e_{Z, L}^T \\ (H_1^T \otimes I_{m_2})\, e_{Z, R}^T \end{pmatrix}.
$$

Thus the pure-$Z$ syndrome equations decouple into $n_2$ independent copies of the classical parity-check system $H_1$ on $Q_L$ and $m_2$ independent copies of $H_1^T$ on $Q_R$, supporting a componentwise classical syndrome decoder on each copy; symmetrically, pure-$X$ syndromes split via $H_Z'$ into copies of $H_2$ and $H_2^T$. Note that this is a factorization of the **syndrome equations** (and hence permits componentwise decoding), not an unconditional equivalence between separate componentwise most-likely-error decoding and joint maximum-likelihood logical-coset decoding, because pure-$Z$ stabilizers couple the two blocks through $H_Z'$.

**(2) Explicit lifted-product pure-$Z$ distance example.** In the bias-tailored lifted-product setting, Roffe et al. (2023, Section 4.6) construct explicit quasi-cyclic examples whose pure-$Z$ logical operators exhibit enhanced distance relative to the unbiased code distance (as demonstrated on their lifted-product family in Sections 4.6 and 5).

## Proof sketch

Because Pauli-$Z$ errors commute with every $Z$-component of a stabilizer and anticommute solely with its $X$-component, the pure-$Z$ syndrome map is $e_Z \mapsto H_X' e_Z^T$. Substituting the block-diagonal form $H_X' = \operatorname{diag}(H_1 \otimes I_{n_2},\, H_1^T \otimes I_{m_2})$ from Roffe et al. (2023, Section 4.3, Eq. (26)) separates the syndrome checks into $n_2$ disjoint systems governed by $H_1$ on $Q_L$ and $m_2$ disjoint systems governed by $H_1^T$ on $Q_R$, and symmetrically for pure-$X$ errors via $H_Z'$.

## Depends on

- [Bias-tailored hypergraph-product and lifted-product quantum LDPC codes](bias-tailored-hypergraph-and-lifted-product-qldpc-codes.md)
- [One-dimensional decoupling of the $XZZX$ surface code under pure dephasing](xzzx-surface-code-one-dimensional-decoupling-under-pure-dephasing.md)

## Proof depends on

- [Bias-tailored hypergraph-product and lifted-product quantum LDPC codes](bias-tailored-hypergraph-and-lifted-product-qldpc-codes.md)
- [One-dimensional decoupling of the $XZZX$ surface code under pure dephasing](xzzx-surface-code-one-dimensional-decoupling-under-pure-dephasing.md)

## Sources

- J. Roffe, L. Z. Cohen, A. O. Quintavalle, D. Chandra and E. T. Campbell, *Bias-tailored quantum LDPC codes*, Quantum 7 (2023), 1005 (`arXiv:2202.01702v3`), Section 4.3 (Eq. (26)), Section 4.6, and Section 5. [https://doi.org/10.22331/q-2023-05-15-1005](https://doi.org/10.22331/q-2023-05-15-1005), [https://arxiv.org/abs/2202.01702v3](https://arxiv.org/abs/2202.01702v3)
