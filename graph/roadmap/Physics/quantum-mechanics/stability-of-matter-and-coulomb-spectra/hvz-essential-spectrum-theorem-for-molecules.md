# HVZ essential spectrum theorem for molecular Hamiltonians

The essential spectrum of the clamped-nuclei Hamiltonian of $N$ electrons starts at the ground state energy of the same nuclei with $N-1$ electrons, and for an atom it is the whole half-line above that energy: the cheapest way to reach the continuum is to remove one electron to infinity.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$ with electron kinetic energy $-\frac12\Delta$, and treat the electrons as spinless fermions. Fix $K\ge1$ nuclei with charges $Z_k > 0$ at distinct positions $R_k$, and for $M\ge1$ let

$$H_M=\sum_{i=1}^M\Big(-\tfrac12\Delta_i-\sum_{k=1}^K\frac{Z_k}{|x_i-R_k|}\Big)+\sum_{1\le i < j\le M}\frac1{|x_i-x_j|}+U,\qquad U=\sum_{1\le k < l\le K}\frac{Z_kZ_l}{|R_k-R_l|},$$

self-adjoint on $H^2\cap L^2_{\mathrm a}((\mathbb R^3)^M)$, where $L^2_{\mathrm a}((\mathbb R^3)^M)$ is the space of $\Psi(x_1,\dots,x_M)$, $x_i\in\mathbb R^3$, antisymmetric under every exchange of two variables. Put $E_M=\inf\operatorname{spec}H_M$ for $M\ge1$ and $E_0=U$. This operator is the spinless analogue of the linked clamped-nuclei electronic Hamiltonian, stated there for integer charges and two spin states, with real charges $Z_k>0$ and the nuclear repulsion $U$ added as that page allows.

Theorem. For every $N\ge1$:

1. $\inf\sigma_{\mathrm{ess}}(H_N)=E_{N-1}$. Consequently $E_N\le E_{N-1}$, the spectrum of $H_N$ below $E_{N-1}$ consists of isolated eigenvalues of finite multiplicity, and $E_N$ is an isolated eigenvalue of $H_N$ if and only if $E_N < E_{N-1}$.
2. For an atom ($K=1$), $\sigma_{\mathrm{ess}}(H_N)=[E_{N-1},\infty)$.

## Context

Graduate. The theorem is due to Hunziker, van Winter and Zhislin. For general $N$-body systems the threshold is the minimum over all nontrivial cluster decompositions of the sum of the cluster ground state energies; for clamped nuclei this minimum is attained by detaching one free electron. The nuclear repulsion $U$ only shifts the spectrum. Part 1 is Lewin's Theorem 2.1 (HVZ for a nonnegative two-body interaction), stated for either statistics and applied to atoms and molecules in his Example 2.7, where the electrons are spinless fermions on $L^2_{\mathrm a}((\mathbb R^3)^N)$; Lewin notes that a similar result holds for particles with internal degrees of freedom such as spin (Remark 2.6), and, as the title of their 1965 paper says, Zhislin and Sigalov studied the spectrum for atoms on the subspaces corresponding to irreducible representations of the permutation group. Part 2 is stated by Nam for atoms with spinless fermionic electrons, citing Teschl. Teschl proves $\sigma_{\mathrm{ess}}(H_N)=[E_{N-1},\infty)$ for an atom on $L^2(\mathbb R^{3N})$ without symmetry restrictions, attributes it to Zhislin, van Winter and Hunziker, and notes that the same proof applies with additional nuclei at fixed positions (Teschl, §11.2, pp. 242–245). Nam and Teschl take kinetic energy $-\Delta$; dilating lengths by a factor $2$ turns $-\frac12\Delta$ into $-2\Delta$ and the Coulomb terms into twice themselves, so the statements carry over with rescaled nuclear positions.

## Depends on

- [Clamped-nuclei electronic Hamiltonian](../../../Chemistry/quantum-chemistry-and-spectroscopy/molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)

## Proof depends on

- [Kato–Rellich essential self-adjointness of molecular Coulomb Hamiltonians](kato-rellich-self-adjointness-of-molecular-hamiltonians.md)

## Expansion

Inclusion $[E_{N-1},\infty)\subset\sigma_{\mathrm{ess}}$: antisymmetrize products of an approximate ground state of $H_{N-1}$ with a plane-wave packet of energy $\lambda\ge0$ escaping to infinity; this gives a Weyl sequence at $E_{N-1}+\lambda$. The same trial states give $E_N\le E_{N-1}$. Reverse inclusion: use a partition of unity of Ruelle–Simon type, $\sum_{a=0}^NJ_a^2=1$ on the configuration space, homogeneous of degree $0$ outside a ball, with $J_0$ compactly supported and, for $a\ge1$, $J_a$ symmetric in the coordinates of the other electrons and supported where $|x_a|\ge c|x|$ for some $c > 0$, so that electron $a$ is far from all nuclei. It need not be far from the other electrons: a close pair can escape together. The IMS localization formula gives $H_N=\sum_aJ_aH_NJ_a-\frac12\sum_a|\nabla J_a|^2$. On the support of $J_a$, drop the repulsion between electron $a$ and the others, which is nonnegative, and its kinetic energy; its attraction to the nuclei decays, and what remains is $H_{N-1}$ in the other variables, bounded below by $E_{N-1}$. The gradient terms decay as well. Persson's characterization $\inf\sigma_{\mathrm{ess}}=\lim_{R\to\infty}\inf\{\langle\psi,H\psi\rangle:\psi\in C_c^\infty,\ \|\psi\|=1,\ \psi=0\text{ on }B_R\}$ then gives $\inf\sigma_{\mathrm{ess}}\ge E_{N-1}$. Missing prerequisites: Weyl sequences and the essential spectrum, the IMS localization formula, Ruelle–Simon partitions of unity, and Persson's theorem.

## Sources

- Walter Hunziker, *On the spectra of Schrödinger multiparticle Hamiltonians*, Helvetica Physica Acta 39 (1966), 451–462.
- Mathieu Lewin, *Geometric methods for nonlinear many-body quantum systems*, Journal of Functional Analysis 260 (2011), no. 12, 3535–3595, §2.2: the setting (2.6)–(2.9), Example 2.7, Theorem 2.1 and Remark 2.6, and the discussion following Theorem 2.1; numbers from arXiv:1009.2836v3. <https://doi.org/10.1016/j.jfa.2010.11.017>
- Phan Thành Nam, *The ionization problem in quantum mechanics*, in *The Physics and Mathematics of Elliott Lieb*, EMS Press, 2022, 93–120, §1 (Eqs. (1)–(4) and the paragraph on the HVZ theorem); numbers from arXiv:2206.15393v1. <https://doi.org/10.4171/90-2/34>
- G. M. Zhislin and A. G. Sigalov, *The spectrum of the energy operator for atoms with fixed nuclei on subspaces corresponding to irreducible representations of the group of permutations*, Izvestiya Akademii Nauk SSSR, Seriya Matematicheskaya 29 (1965), 835–860.
- Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, Graduate Studies in Mathematics 99, American Mathematical Society, 2009, Chapter 11, §11.2, Theorem 11.2 (HVZ, p. 242) and its proof with Lemma 11.3 (IMS localization formula, pp. 242–245). <https://doi.org/10.1090/gsm/099>
