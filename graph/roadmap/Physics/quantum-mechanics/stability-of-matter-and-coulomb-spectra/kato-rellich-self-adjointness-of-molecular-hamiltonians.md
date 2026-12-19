# Kato–Rellich essential self-adjointness of molecular Coulomb Hamiltonians

Molecular Coulomb Hamiltonians are self-adjoint on the Sobolev space $H^2$, essentially self-adjoint on smooth compactly supported functions, and bounded below, because each Coulomb term is an infinitesimally small perturbation of the Laplacian.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$. Consider $n$ particles with masses $m_i > 0$, charges $e_i\in\mathbb R$ and positions $y_i\in\mathbb R^3$, and optionally $K$ clamped point charges $Z_k\in\mathbb R$ at fixed positions $R_k$. Let

$$H=\sum_{i=1}^n-\frac1{2m_i}\Delta_i+\sum_{1\le i < j\le n}\frac{e_ie_j}{|y_i-y_j|}+\sum_{i=1}^n\sum_{k=1}^K\frac{e_iZ_k}{|y_i-R_k|}+U,$$

where $U$ is any real constant (for example the nuclear repulsion $\sum_{k < l}Z_kZ_l/|R_k-R_l|$), acting on $L^2(\mathbb R^{3n})$. This covers the clamped-nuclei electronic Hamiltonian (electrons with $m_i=1$, $e_i=-1$) and the full molecular Hamiltonian with dynamic nuclei. It generalizes the linked clamped-nuclei electronic Hamiltonian, stated there for integer charges and two spin states, to real charges and, through the spin statement below, to $q$ spin states, with the nuclear repulsion added as a constant as that page allows.

Theorem. The operator $H$ with domain $H^2(\mathbb R^{3n})$ is self-adjoint and bounded below, and $H$ restricted to $C_c^\infty(\mathbb R^{3n})$ is essentially self-adjoint. More precisely, the Coulomb part $W=H-\sum_i-\frac1{2m_i}\Delta_i$ satisfies: for every $\varepsilon > 0$ there is $C_\varepsilon$ with $\|W\psi\|\le\varepsilon\|\Delta\psi\|+C_\varepsilon\|\psi\|$ for all $\psi\in H^2(\mathbb R^{3n})$. The same holds with spin, on $L^2((\mathbb R^3\times\{1,\dots,q\})^n)$, and on every subspace of functions with prescribed permutation symmetry of identical particles, which reduces $H$.

## Context

Graduate. This is Kato's foundational result that molecular quantum mechanics is well posed: the Hamiltonian generates a unitary time evolution and has a spectral theorem. Teschl proves the equal-mass form with the nuclei fixed: each potential depending on the first three coordinates of a unitary change of variables is $-\Delta$-bounded with bound $0$, so the Kato–Rellich theorem applies (Teschl, Theorem 11.1).

## Depends on

- [Molecular Coulomb Hamiltonian](../../../Chemistry/quantum-chemistry-and-spectroscopy/molecular-hamiltonian-and-born-oppenheimer/molecular-coulomb-hamiltonian.md)
- [Clamped-nuclei electronic Hamiltonian](../../../Chemistry/quantum-chemistry-and-spectroscopy/molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)

## Proof depends on

None.

## Expansion

Hardy's inequality in $\mathbb R^3$ gives $\int|f|^2/|x|^2\le4\int|\nabla f|^2$, hence $\|f/|x|\|\le2\|\nabla f\|\le\varepsilon\|\Delta f\|+\varepsilon^{-1}\|f\|$ in three variables. For a pair term $1/|y_i-y_j|$, change to relative and centre-of-mass coordinates and apply this in the relative variable, using that the partial Laplacian in that variable is bounded by a constant times the full Laplacian in Fourier space. Sum the finitely many terms to get relative bound $0$. Kato–Rellich then gives self-adjointness on $D(-\Delta)=H^2$ and a lower bound, and $C_c^\infty$ is a core of $-\Delta$, hence of $H$. Missing prerequisites: the Kato–Rellich theorem for unbounded operators on Hilbert space, Hardy's inequality, and $H^2(\mathbb R^{d})$ as the domain of the Laplacian with $C_c^\infty$ as a core.

## Sources

- Tosio Kato, *Fundamental Properties of Hamiltonian Operators of Schrodinger Type*, Transactions of the American Mathematical Society 70 (1951), no. 2, 195–211. <https://doi.org/10.2307/1990366>
- Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, Graduate Studies in Mathematics 99, American Mathematical Society, 2009, §6.1, Theorem 6.4 (Kato–Rellich, p. 135), and Chapter 11, §11.1, Theorem 11.1 (pp. 239–241). <https://doi.org/10.1090/gsm/099>
- Tosio Kato, *Perturbation Theory for Linear Operators*, Classics in Mathematics, Springer, 1995, Chapter V (Operators in Hilbert spaces, pp. 251–308). <https://doi.org/10.1007/978-3-642-66282-9>
