# Many-body non-relativistic Coulomb Hamiltonian

The non-relativistic Coulomb Hamiltonian for $N$ fermions with $q$ spin states and $K$ fixed nuclei at positions $R_1, \dots, R_K \in \mathbb{R}^3$ with charges $Z_j > 0$ acts on the antisymmetric space $\bigwedge^N L^2(\mathbb{R}^3; \mathbb{C}^q)$.

Let $N \ge 1$, $K \ge 1$, and $q \ge 1$ (for electrons, $q = 2$ spin states). Fix nuclear charges $Z_1, \dots, Z_K > 0$ and pairwise distinct nuclear positions $R = (R_1, \dots, R_K) \in (\mathbb{R}^3)^K$ ($R_k \neq R_l$ for $k \neq l$). In units with $\hbar^2 / (2m) = 1$ and elementary charge $e = 1$, define the Coulomb potential energy on $(\mathbb{R}^3)^N$ by

$$
V_{N,K}(x_1, \dots, x_N; R) = -\sum_{i=1}^{N} \sum_{j=1}^{K} \frac{Z_j}{|x_i - R_j|} + \sum_{1 \le i < l \le N} \frac{1}{|x_i - x_l|} + \sum_{1 \le j < k \le K} \frac{Z_j Z_k}{|R_j - R_k|}.
$$

The fermionic $N$-particle Hilbert space is the antisymmetric tensor power

$$
\mathcal{H}_N^{\mathrm{F}} = \bigwedge_{i=1}^{N} L^2(\mathbb{R}^3; \mathbb{C}^q) \subset L^2\big((\mathbb{R}^3)^N; (\mathbb{C}^q)^{\otimes N}\big),
$$

consisting of functions $\psi(x_1, s_1; \dots; x_N, s_N)$ that change sign under transposition of any two particle labels $(x_i, s_i) \leftrightarrow (x_j, s_j)$ (the Pauli exclusion principle). On the antisymmetric $H^1$ form domain $\mathcal{Q}_N = H^1 \cap \mathcal{H}_N^{\mathrm{F}}$, the *many-body Coulomb Hamiltonian* is the quadratic form and self-adjoint operator (by Kato–Rellich)

$$
H_{N,K}(R) = \sum_{i=1}^{N} (-\Delta_{x_i}) + V_{N,K}(x_1, \dots, x_N; R).
$$

Its ground-state energy for fixed nuclear positions is

$$
E_0(N, K; R) = \inf\big\{\langle \psi, H_{N,K}(R) \psi \rangle : \psi \in \mathcal{Q}_N,\; \|\psi\|_2 = 1\big\}.
$$

## Depends on

- [Antisymmetrized products and the exclusion principle](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/identical-particles/antisymmetrized-products-and-the-exclusion-principle.md): antisymmetrized tensor powers and the Pauli exclusion principle

## Proof depends on

- [Antisymmetrized products and the exclusion principle](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/identical-particles/antisymmetrized-products-and-the-exclusion-principle.md): orthogonal projection onto the antisymmetric subspace

## Sources

- E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University Press, 2010, Chapter 3, §3.2.1 (Many-Body Hamiltonians and Stability: Models with Static Nuclei), [doi:10.1017/CBO9780511819681](https://doi.org/10.1017/CBO9780511819681).
- F. J. Dyson and A. Lenard, "Stability of matter. I", *Journal of Mathematical Physics* 8 (1967), 423–434, §I, [doi:10.1063/1.1705209](https://doi.org/10.1063/1.1705209).
