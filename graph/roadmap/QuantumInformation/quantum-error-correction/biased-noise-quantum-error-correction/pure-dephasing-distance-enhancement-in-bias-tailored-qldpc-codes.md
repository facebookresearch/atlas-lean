# Pure-dephasing syndrome decoupling and distance lower bound in bias-tailored qLDPC codes

Under pure $Z$-noise, the $XZZX$-deformed hypergraph-product code $\operatorname{HGP}_{XZ}(H_1, H_2)$ decouples into $n_2$ independent copies of the classical code $H_1$ and $m_2$ copies of $H_1^T$, giving the pure-$Z$ distance lower bound $d_Z(\operatorname{HGP}_{XZ}(H_1, H_2)) \ge \min(d(H_1), d(H_1^T))$ independently of $H_2$.

Let $\operatorname{HGP}_{XZ}(H_1, H_2)$ be the bias-tailored hypergraph-product code formed from classical parity-check matrices $H_1 \in \mathbb{F}_2^{m_1 \times n_1}$ and $H_2 \in \mathbb{F}_2^{m_2 \times n_2}$ by applying Hadamard gates to the right qubit block $Q_R$. For any binary matrix $H$, denote by $d(H) := \min\{\operatorname{wt}(x) : x \in \ker(H) \setminus \{0\}\}$ the classical minimum distance (with $d(H) = \infty$ if $\ker(H) = \{0\}$).

**(Theorem, Roffe et al. 2023, Sections 4.1–4.3 and Example 4.1.)**

**(1) Block-diagonal pure-$Z$ syndrome map.** A pure-$Z$ error vector $e_Z = (e_{Z, L}, e_{Z, R}) \in \mathbb{F}_2^{n_1 n_2} \times \mathbb{F}_2^{m_1 m_2}$ triggers syndromes determined exclusively by the $X$-component $H_X'$ of the deformed check matrix:

$$
s(e_Z) = H_X' e_Z^T = \begin{pmatrix} (H_1 \otimes I_{n_2})\, e_{Z, L}^T \\ (H_1^T \otimes I_{m_2})\, e_{Z, R}^T \end{pmatrix}.
$$

Consequently, under pure $Z$-noise, decoding $\operatorname{HGP}_{XZ}(H_1, H_2)$ decouples identically into $n_2$ independent classical decodings of $H_1$ on $Q_L$ and $m_2$ independent classical decodings of $H_1^T$ on $Q_R$, while pure $X$-noise symmetrically decouples into copies of $H_2$ and $H_2^T$.

**(2) Pure-$Z$ distance lower bound.** Every nontrivial pure-$Z$ logical operator is a nonzero element of $\ker(H_X')$, yielding the lower bound

$$
d_Z\bigl(\operatorname{HGP}_{XZ}(H_1, H_2)\bigr) \ge \min\bigl(d(H_1),\, d(H_1^T)\bigr),
$$

which depends solely on $H_1$.

## Proof sketch

Because $Z$-errors commute with every $Z$-component of a stabilizer and anticommute only with its $X$-component, the pure-$Z$ syndrome map is $e_Z \mapsto H_X' e_Z^T$. By the block-diagonal form $H_X' = \operatorname{diag}(H_1 \otimes I_{n_2},\, H_1^T \otimes I_{m_2})$, the kernel splits as $\ker(H_X') = (\ker(H_1) \otimes \mathbb{F}_2^{n_2}) \oplus (\ker(H_1^T) \otimes \mathbb{F}_2^{m_2})$, whose minimum nonzero Hamming weight is $\min(d(H_1), d(H_1^T))$. Since every nontrivial pure-$Z$ logical operator is a nonzero element of $\ker(H_X')$, $d_Z \ge \min(d(H_1), d(H_1^T))$.

## Depends on

- [Bias-tailored hypergraph-product and lifted-product quantum LDPC codes](bias-tailored-hypergraph-and-lifted-product-qldpc-codes.md)
- [One-dimensional decoupling of the $XZZX$ surface code under pure dephasing](xzzx-surface-code-one-dimensional-decoupling-under-pure-dephasing.md)

## Proof depends on

- [Bias-tailored hypergraph-product and lifted-product quantum LDPC codes](bias-tailored-hypergraph-and-lifted-product-qldpc-codes.md)
- [One-dimensional decoupling of the $XZZX$ surface code under pure dephasing](xzzx-surface-code-one-dimensional-decoupling-under-pure-dephasing.md)

## Sources

- J. Roffe, L. Z. Cohen, A. O. Quintavalle, D. Chandra and E. T. Campbell, *Bias-tailored quantum LDPC codes*, Quantum 7 (2023), 1005 (`arXiv:2202.01702`), Sections 4.1–4.3 (Example 4.1) and Section 5. [https://doi.org/10.22331/q-2023-05-15-1005](https://doi.org/10.22331/q-2023-05-15-1005)
