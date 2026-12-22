# Clifford-deformed stabilizer codes

A Clifford-deformed stabilizer code applies a local tensor product of single-qubit Clifford unitaries $C = \bigotimes_{j=1}^n C_j$ to a base stabilizer group $\mathcal{S}$, preserving code parameters $[[n, k, d]]$ while transforming Pauli error syndromes to exploit noise bias.

Let $\mathcal{S} \subset \mathcal{P}_n$ be an $n$-qubit stabilizer group ($-I \notin \mathcal{S}$) defining an $[[n, k, d]]$ stabilizer code with code space $\mathcal{C}(\mathcal{S})$, and let $\mathcal{C}_1 \subset PU(2) = U(2)/U(1)$ denote the projective single-qubit Clifford group, namely the image of $\langle H, S \rangle \subset U(2)$ in $PU(2)$ (acting on single-qubit Paulis $\{X, Y, Z\}$ by all six permutations $S_3$, up to signs).

**(1) Definition of Clifford deformation.** Given a local single-qubit Clifford operator $C = \bigotimes_{j=1}^{n} C_j$ (with each $C_j$ a representative in $\langle H, S \rangle$ of an element of $\mathcal{C}_1$), the *Clifford-deformed stabilizer code* has stabilizer group

$$
\mathcal{S}_C := C \mathcal{S} C^\dagger = \{C g C^\dagger : g \in \mathcal{S}\},
$$

code space $\mathcal{C}(\mathcal{S}_C) = C\,\mathcal{C}(\mathcal{S})$, and logical operators $\bar{P}_C = C \bar{P} C^\dagger$.

**(2) Invariance of code parameters and transformation of biased-noise distance.** Let $\langle \mathcal{S}_C, iI \rangle = \{\omega g : \omega \in \{\pm 1, \pm i\},\, g \in \mathcal{S}_C\}$ denote the phased stabilizer group and $N_{\mathcal{P}_n}(\mathcal{S}_C)$ its Pauli normalizer. Because each $C_j$ preserves single-qubit Pauli weight, $\mathcal{S}_C$ has the exact same $[[n, k, d]]$ parameters as $\mathcal{S}$. However, because $C_j$ permutes $\{X_j, Y_j, Z_j\}$ independently at each qubit $j$, the *pure-$Z$ distance*

$$
d_Z(\mathcal{S}_C) := \min\bigl\{\operatorname{wt}(E) : E \in \mathcal{P}_Z^{(n)} \cap \bigl(N_{\mathcal{P}_n}(\mathcal{S}_C) \setminus \langle \mathcal{S}_C, iI \rangle\bigr)\bigr\}
$$

(with $\min \emptyset = \infty$, and analogously for $d_X, d_Y$) and the structure of $Z$-error syndromes can change dramatically: a CSS code with $d_Z = O(\sqrt{n})$ can be Clifford-deformed into a non-CSS stabilizer code with pure-$Z$ distance up to $\Theta(n)$ (for instance, the rotated $XY$ surface code with odd linear dimensions achieves $d_Z = d^2$, Tuckett et al. 2019, Section III E, Theorem 2; on compatible bipartite lattices, Hadamard deformation similarly produces the $XZZX$ surface code, whose uniform plaquette definition also extends to non-bipartite periodic $d \times (d + 1)$ tori with $d_Z = d(d + 1)$, Bonilla Ataides et al. 2021, Results).

## Depends on

- [Biased Pauli noise channel and noise bias parameter](biased-pauli-noise-channel-and-noise-bias.md)
- [Stabilizer group](../stabilizer-codes/stabilizer-group.md)
- [Conjugation of Pauli operators by H, S, and CNOT](../clifford-group/conjugation-of-pauli-operators-by-h-s-and-cnot.md)

## Proof depends on

- [Stabilizer group](../stabilizer-codes/stabilizer-group.md)
- [Conjugation of Pauli operators by H, S, and CNOT](../clifford-group/conjugation-of-pauli-operators-by-h-s-and-cnot.md)

## Sources

- D. K. Tuckett, S. D. Bartlett and S. T. Flammia, *Ultrahigh Error Threshold for Surface Codes with Biased Noise*, Phys. Rev. Lett. 120 (2018), 050505. [https://doi.org/10.1103/PhysRevLett.120.050505](https://doi.org/10.1103/PhysRevLett.120.050505)
- D. K. Tuckett, A. S. Darmawan, C. T. Chubb, S. Bravyi, S. D. Bartlett and S. T. Flammia, *Tailoring Surface Codes for Highly Biased Noise*, Phys. Rev. X 9 (2019), 041031, Section III E, Theorem 2. [https://doi.org/10.1103/PhysRevX.9.041031](https://doi.org/10.1103/PhysRevX.9.041031)
- J. P. Bonilla Ataides, D. K. Tuckett, S. D. Bartlett, S. T. Flammia and B. J. Brown, *The XZZX surface code*, Nat. Commun. 12 (2021), 2172 (`arXiv:2009.07851v3`), Results. [https://doi.org/10.1038/s41467-021-22274-1](https://doi.org/10.1038/s41467-021-22274-1), [https://arxiv.org/abs/2009.07851v3](https://arxiv.org/abs/2009.07851v3)
- A. Dua, A. Kubica, L. Jiang, S. T. Flammia and M. J. Gullans, *Clifford-Deformed Surface Codes*, PRX Quantum 5 (2024), 010347, Section II. [https://doi.org/10.1103/PRXQuantum.5.010347](https://doi.org/10.1103/PRXQuantum.5.010347)
