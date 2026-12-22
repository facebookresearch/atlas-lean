# Random-bond eight-vertex statistical-mechanics mapping for biased surface codes

Under biased Pauli noise $(p_X, p_Y, p_Z)$, logical coset probabilities of Clifford-deformed surface codes map to partition functions of a 2D random-bond eight-vertex (Ashkin–Teller) model on the generalized Nishimori sheet, with local Clifford deformations permuting the couplings $(J_X, J_Y, J_Z)$ and $J_Z \to \infty$ locking $J_Z$-coupled spins at infinite bias.

Let $\mathcal{C}$ be a 2D Clifford-deformed surface code (such as CSS, $XY$, or $XZZX$) under i.i.d. single-qubit biased Pauli noise $(p_I, p_X, p_Y, p_Z)$ with $p_I = 1 - p_X - p_Y - p_Z > 0$ and $p_X, p_Y, p_Z > 0$.

**(Theorem, Tuckett et al. 2019, Section III; Bonilla Ataides et al. 2021; Dua et al. 2024, Section III A, Eqs. (3)–(4).)**

**(1) Bulk eight-vertex / Ashkin–Teller statistical-mechanics mapping.** Assigning binary Ising spins $s_p \in \{-1, +1\}$ to stabilizer check generators on the check lattice maps the bulk coset probability $\Pr([E])$ of a Pauli error $E$ (up to an error-independent normalization prefactor) onto the partition function $Z_E = \sum_{\mathbf{s}} \exp(-\beta H_E(\mathbf{s}))$ of a 2D *random-bond eight-vertex (Ashkin–Teller) model* (Dua et al. 2024, Section III A, Eqs. (3)–(4)):

$$
-\beta H_E(\mathbf{s}) = \sum_{e} \Bigl(J_X \xi_e^X \sigma_e^{(1)} + J_Z \xi_e^Z \sigma_e^{(2)} + J_Y \xi_e^X \xi_e^Z \sigma_e^{(1)} \sigma_e^{(2)}\Bigr),
$$

where the disorder signs $\xi_e^X, \xi_e^Z \in \{-1, +1\}$ encode the Pauli type of $E$ on qubit $e$, the spin products $\sigma_e^{(1)}$ and $\sigma_e^{(2)}$ track commutation with $X_e$ and $Z_e$ respectively, and the Nishimori couplings are

$$
J_X = \frac{1}{4}\ln\!\left(\frac{p_I p_X}{p_Y p_Z}\right), \qquad J_Y = \frac{1}{4}\ln\!\left(\frac{p_I p_Y}{p_X p_Z}\right), \qquad J_Z = \frac{1}{4}\ln\!\left(\frac{p_I p_Z}{p_X p_Y}\right).
$$

Applying a local single-qubit Clifford deformation permutes the three couplings $(\xi_e^X J_X, \xi_e^Y J_Y, \xi_e^Z J_Z)$ at qubit $e$ (Dua et al. 2024, Section III A, Eqs. (3)–(4)): in the CSS surface code, $\sigma_e^{(1)}$ and $\sigma_e^{(2)}$ are two-spin products on disjoint $Z$- and $X$-check sublattices, whereas in the $XY$ surface code both $X$-checks and $Y$-checks anticommute with $Z_e$, so $\sigma_e^{(2)}$ becomes a four-spin product coupling both check sublattices.

**(2) Decoupling and infinite-bias regimes.**

- *CSS decoupling under uncorrelated $X$/$Z$ noise:* For the CSS surface code (where $\sigma_e^{(1)}$ and $\sigma_e^{(2)}$ live on disjoint check sublattices), $p_I p_Y = p_X p_Z$ gives $J_Y = 0$ and decouples the bulk Hamiltonian into two independent 2D random-bond Ising models with couplings $J_X$ and $J_Z$. By contrast, in the $XY$ surface code setting $J_Y = 0$ does **not** decouple the two sublattices because the $J_Z$ term carries a four-spin interaction coupling both $X$- and $Y$-checks (Dua et al. 2024, Section III A, Eqs. (3)–(4)).
- *Infinite-$Z$-bias constraint:* In the pure-$Z$ limit ($p_X, p_Y \to 0^+$ with $p_Z = p \in (0, 1/2)$), $J_Z \to +\infty$ freezes every $J_Z$-coupled spin product to $+1$ (Dua et al. 2024, Section III A), leaving the finite coupling $J_X + J_Y = \frac{1}{2}\ln\frac{1 - p}{p}$; for the $XZZX$ code this reduces to decoupled 1D Ising chains with a $50\%$ threshold (Bonilla Ataides et al. 2021, Results).
- *Odd-$d$ rotated planar $XY$ code at pure $Z$-noise:* Because no nontrivial pure-$Z$ stabilizer exists on an odd-$d$ rotated planar $XY$ patch, each stabilizer coset contains **at most** one pure-$Z$ error representative (restricting attention to the supported cosets that contain a pure-$Z$ error, since e.g. at $d = 3$ there are $2^9 = 512$ pure-$Z$ errors across $2^{10} = 1024$ cosets modulo phase); on each supported coset, exact maximum-likelihood decoding compares the weights of the unique pure-$Z$ error and its complement multiplied by $\prod_e Z_e$ (Tuckett et al. 2019, Section III E).

## Depends on

- [$XZZX$ surface code](xzzx-surface-code.md)
- [$XY$ surface code and ultrahigh biased-noise threshold](xy-surface-code-and-biased-noise-threshold.md)
- [Toric code maximum-likelihood decoding and Nishimori mapping](../decoding-and-thresholds-for-surface-and-ldpc-codes/toric-code-maximum-likelihood-decoding-and-nishimori-mapping.md)

## Proof depends on

- [Toric code maximum-likelihood decoding and Nishimori mapping](../decoding-and-thresholds-for-surface-and-ldpc-codes/toric-code-maximum-likelihood-decoding-and-nishimori-mapping.md)
- [One-dimensional decoupling of the $XZZX$ surface code under pure dephasing](xzzx-surface-code-one-dimensional-decoupling-under-pure-dephasing.md)

## Sources

- D. K. Tuckett, A. S. Darmawan, C. T. Chubb, S. Bravyi, S. D. Bartlett and S. T. Flammia, *Tailoring Surface Codes for Highly Biased Noise*, Phys. Rev. X 9 (2019), 041031, Section III. [https://doi.org/10.1103/PhysRevX.9.041031](https://doi.org/10.1103/PhysRevX.9.041031)
- J. P. Bonilla Ataides, D. K. Tuckett, S. D. Bartlett, S. T. Flammia and B. J. Brown, *The XZZX surface code*, Nat. Commun. 12 (2021), 2172 (`arXiv:2009.07851v3`), Results. [https://doi.org/10.1038/s41467-021-22274-1](https://doi.org/10.1038/s41467-021-22274-1), [https://arxiv.org/abs/2009.07851v3](https://arxiv.org/abs/2009.07851v3)
- A. Dua, A. Kubica, L. Jiang, S. T. Flammia and M. J. Gullans, *Clifford-Deformed Surface Codes*, PRX Quantum 5 (2024), 010347 (`arXiv:2201.07802`), Section III A, Eqs. (3)–(4). [https://doi.org/10.1103/PRXQuantum.5.010347](https://doi.org/10.1103/PRXQuantum.5.010347), [https://arxiv.org/abs/2201.07802](https://arxiv.org/abs/2201.07802)
