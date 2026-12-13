# Dyson–Lenard and Lieb–Thirring stability of matter theorem

The ground state energy of $N$ electrons and $K$ nuclei with bounded charges is bounded below by a constant times $N+K$, uniformly in the nuclear positions: Coulomb matter made of fermionic electrons is stable of the second kind.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$, so each electron has kinetic energy operator $-\frac12\Delta$. Fix $q\in\{1,2,3,\dots\}$ electron spin states ($q=2$ for real electrons) and a bound $\bar Z>0$. For $N,K\ge1$, nuclear charges $0 < Z_k\le\bar Z$ and distinct nuclear positions $R=(R_1,\dots,R_K)\in(\mathbb R^3)^K$, let

$$H_N(R)=\sum_{i=1}^N\Big(-\tfrac12\Delta_i-\sum_{k=1}^K\frac{Z_k}{|x_i-R_k|}\Big)+\sum_{1\le i < j\le N}\frac1{|x_i-x_j|}+\sum_{1\le k < l\le K}\frac{Z_kZ_l}{|R_k-R_l|}$$

act on the fermionic space $L^2_{\mathrm{as}}((\mathbb R^3\times\{1,\dots,q\})^N)$ of functions antisymmetric under joint permutations of positions and spin labels, defined as a self-adjoint operator through its quadratic form on $H^1$. Let $E_N(R)=\inf\operatorname{spec}H_N(R)$ (clamped nuclei, nuclear repulsion included). This operator generalizes the linked clamped-nuclei electronic Hamiltonian, stated there for integer charges and two spin states, to real charges $0 < Z_k\le\bar Z$ and $q$ spin states, with the nuclear repulsion added as that page allows.

Theorem. There is a constant $C=C(q,\bar Z) < \infty$ such that

$$E_N(R)\ge -C\,(N+K)$$

for all $N,K\ge1$, all charges $0 < Z_k\le\bar Z$ and all distinct positions $R_1,\dots,R_K$. Since the nuclear kinetic energy is a nonnegative operator, the same lower bound holds for the Hamiltonian with dynamic nuclei of arbitrary masses and arbitrary statistics.

## Context

Graduate/research. Dyson and Lenard gave the first proof, with a very large constant. Lieb and Thirring found a short proof with a physically reasonable constant: a kinetic energy inequality for antisymmetric wavefunctions reduces the problem to a Thomas–Fermi-type functional of the electron density, and Teller's no-binding theorem bounds that functional below by a sum of atomic energies. The route in the Expansion replaces the electron–electron repulsion by the direct Coulomb energy of the density minus an indirect-energy error controlled by the Lieb–Oxford inequality; Lieb and Seiringer present the kinetic energy inequalities in Chapter 4, the electrostatic inequalities in Chapters 5 and 6 and the proof of stability in Chapter 7. The Pauli principle for the electrons is essential: with bosonic negative particles and clamped nuclei the ground state energy decreases like $-N^{5/3}$, and when all charges are mobile bosons it decreases like $-N^{7/5}$ ([Dyson's theorem](dyson-bosonic-matter-instability.md)).

## Depends on

- [Molecular Coulomb Hamiltonian](../../../Chemistry/quantum-chemistry-and-spectroscopy/molecular-hamiltonian-and-born-oppenheimer/molecular-coulomb-hamiltonian.md)
- [Clamped-nuclei electronic Hamiltonian](../../../Chemistry/quantum-chemistry-and-spectroscopy/molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)

## Proof depends on

- [Many-body Lieb–Thirring kinetic energy inequality](../../../Analysis/function-spaces/many-body-lieb-thirring-kinetic-inequality.md)
- [Lieb–Oxford inequality](../../../Chemistry/quantum-chemistry-and-spectroscopy/density-functional-theory/lieb-oxford-inequality.md)
- [Thomas–Fermi functional and energy](../../../Chemistry/quantum-chemistry-and-spectroscopy/thomas-fermi-theory-and-heavy-atoms/thomas-fermi-functional-and-energy.md)
- [Teller's no-binding theorem in Thomas–Fermi theory](../../../Chemistry/quantum-chemistry-and-spectroscopy/thomas-fermi-theory-and-heavy-atoms/teller-no-binding-theorem-in-thomas-fermi-theory.md)

## Expansion

For a normalized fermionic $\Psi$ with density $\rho_\Psi$, the many-body kinetic energy inequality gives $\langle\Psi,\sum_i-\frac12\Delta_i\Psi\rangle\ge\frac12K_3q^{-2/3}\int\rho_\Psi^{5/3}$. The Lieb–Oxford inequality bounds the electron–electron repulsion below by $D(\rho_\Psi,\rho_\Psi)-1.58\int\rho_\Psi^{4/3}$. This reduces $\langle\Psi,H_N\Psi\rangle$ to a Thomas–Fermi functional of $\rho_\Psi$, with half of the kinetic constant kept aside, minus $1.58\int\rho_\Psi^{4/3}$. Teller's no-binding theorem bounds the infimum of that functional below by the sum of the $K$ atomic Thomas–Fermi energies, each of order $-\bar Z^{7/3}$ by scaling. Finally, absorb the $\int\rho^{4/3}$ error into the kept kinetic term and $\int\rho=N$ by Hölder's inequality. Missing prerequisites: the Thomas–Fermi functional of the linked page with a general kinetic constant in place of $\gamma_q$, together with its atomic scaling $E^{\mathrm{TF}}(Z)\propto-Z^{7/3}$, and the monotonicity of the neutral energy in the electron number, and the form realization of $H_N(R)$ on the antisymmetric subspace.

## Sources

- Freeman J. Dyson and A. Lenard, *Stability of Matter. I*, Journal of Mathematical Physics 8 (1967), no. 3, 423–434. <https://doi.org/10.1063/1.1705209>
- Elliott H. Lieb and Walter E. Thirring, *Bound for the Kinetic Energy of Fermions Which Proves the Stability of Matter*, Physical Review Letters 35 (1975), no. 11, 687–689. <https://doi.org/10.1103/physrevlett.35.687>
- Elliott H. Lieb and Robert Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University Press, 2009, Chapter 4 (Lieb–Thirring and Related Inequalities, pp. 62–88), Chapter 5 (Electrostatic Inequalities, pp. 89–104), Chapter 6 (An Estimation of the Indirect Part of the Coulomb Energy, pp. 105–120) and Chapter 7 (Stability of Non-Relativistic Matter, pp. 121–138). <https://doi.org/10.1017/cbo9780511819681>
