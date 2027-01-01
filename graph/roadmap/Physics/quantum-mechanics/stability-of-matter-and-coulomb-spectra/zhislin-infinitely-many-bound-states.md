# Zhislin's theorem on infinitely many bound states of neutral atoms and positive ions

If the number of electrons satisfies $N < Z_{\mathrm{tot}}+1$, where $Z_{\mathrm{tot}}$ is the total nuclear charge, then the clamped-nuclei Hamiltonian has infinitely many eigenvalues below its essential spectrum; in particular neutral atoms, neutral molecules and positive ions have ground states.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$ with electron kinetic energy $-\frac12\Delta$, and treat the electrons as spinless fermions, as in the HVZ theorem. Fix $K\ge1$ nuclei with charges $Z_k > 0$ (not necessarily integers) at distinct positions $R_k$, $Z_{\mathrm{tot}}=\sum_kZ_k$, and let $H_N$ be the clamped-nuclei electronic Hamiltonian (nuclear repulsion included) on $H^2\cap L^2_{\mathrm a}((\mathbb R^3)^N)$, the antisymmetric functions of $x_1,\dots,x_N\in\mathbb R^3$, with $E_M=\inf\operatorname{spec}H_M$ and $E_0$ the nuclear repulsion. This operator is the spinless analogue of the linked clamped-nuclei electronic Hamiltonian, stated there for integer charges and two spin states, with real charges $Z_k>0$ and the nuclear repulsion added as that page allows.

Theorem. If $N\ge1$ and

$$N < Z_{\mathrm{tot}}+1,$$

then $H_N$ has infinitely many eigenvalues, counted with multiplicity, in $(-\infty,E_{N-1})$, where $E_{N-1}=\inf\sigma_{\mathrm{ess}}(H_N)$. In particular $E_N < E_{N-1}$ and $E_N$ is an eigenvalue. For atoms ($K=1$, charge $Z$) the condition reads $N < Z+1$.

## Context

Graduate. The condition says that when one electron is far away, the remaining $N-1$ electrons and the nuclei have net positive charge $Z_{\mathrm{tot}}-N+1 > 0$, whose long-range Coulomb attraction supports infinitely many Rydberg-like states. In the critical case $N=Z_{\mathrm{tot}}+1$ the outer electron sees no net charge and the conclusion can fail: Hill proved that the hydrogen anion $\mathrm H^-$ ($K=1$, $Z=1$, $N=2$), on the full space of functions of two positions, has only one bound state. That state is symmetric, so on the antisymmetric space of this page $H_2$ has no eigenvalue below $E_1$. For atoms and molecules with spinless fermionic electrons, Lewin states the theorem (a ground state and infinitely many excited states as soon as $N < Z_{\mathrm{tot}}+1$) after his HVZ Theorem 2.1, crediting Zhislin and Sigalov. For atoms, the existence of a ground state when $N < Z+1$ is Theorem 1 of Nam's survey, which states it with spin ignored and recalls that the essential spectrum is $[E_{N-1},\infty)$ by the HVZ theorem. As the title of their 1965 paper says, Zhislin and Sigalov studied the spectrum for atoms on the subspaces corresponding to irreducible representations of the permutation group. The question of how many electrons beyond $Z+1$ an atom can bind is the [sharp ionization conjecture](../sharp-ionization-conjecture.md).

## Depends on

- [Clamped-nuclei electronic Hamiltonian](../../../Chemistry/quantum-chemistry-and-spectroscopy/molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)
- [HVZ essential spectrum theorem for molecular Hamiltonians](hvz-essential-spectrum-theorem-for-molecules.md)

## Proof depends on

- [HVZ essential spectrum theorem for molecular Hamiltonians](hvz-essential-spectrum-theorem-for-molecules.md)
- [Kato–Rellich essential self-adjointness of molecular Coulomb Hamiltonians](kato-rellich-self-adjointness-of-molecular-hamiltonians.md)

## Expansion

By the min-max principle it suffices to find, for every $n$, an $n$-dimensional subspace of the form domain on which the energy is strictly below $E_{N-1}$. Argue by induction on $N$; for $N=1$ the core is empty, with energy $E_0$. For $N\ge2$ the induction hypothesis gives a ground state of $H_{N-1}$ below its essential spectrum, which decays exponentially. Cutting it off at radius $L/2$ gives a normalized $\Phi_L$ supported where all $|x_i| < L/2$, with energy $E_{N-1}+o(1/L)$. Fix $n$ and take $n$ normalized radial one-electron functions $f_1,\dots,f_n$ supported in the disjoint shells $\{2^{j-1}L < |x| < 2^jL\}$, with kinetic energy of order $L^{-2}$. The supports of $\Phi_L$ and of the $f_j$ are disjoint, so the antisymmetrized products $\mathcal A(\Phi_L\otimes f_j)$ are orthogonal, the energy form has no cross terms between them, and there are no exchange terms. For $L$ larger than all $2|R_k|$, Newton's theorem for the radial density $|f_j|^2$ gives the energy $E_{N-1}+o(1/L)+\langle f_j,(-\frac12\Delta-(Z_{\mathrm{tot}}-N+1)/|x|)f_j\rangle$. The Coulomb term is at most $-(Z_{\mathrm{tot}}-N+1)/(2^nL)$. For fixed $n$ and large $L$ it dominates both the kinetic term of order $L^{-2}$ and the error $o(1/L)$, so the energy is strictly below $E_{N-1}$ on the span. Missing prerequisites: the min-max principle for self-adjoint operators bounded below, Newton's theorem, and the exponential decay of eigenfunctions below the essential spectrum.

## Sources

- Grigorii M. Zhislin, *A study of the spectrum of the Schrödinger operator for a system of several particles*, Trudy Moskovskogo Matematicheskogo Obshchestva 9 (1960), 81–120.
- G. M. Zhislin and A. G. Sigalov, *The spectrum of the energy operator for atoms with fixed nuclei on subspaces corresponding to irreducible representations of the group of permutations*, Izvestiya Akademii Nauk SSSR, Seriya Matematicheskaya 29 (1965), 835–860.
- Mathieu Lewin, *Geometric methods for nonlinear many-body quantum systems*, Journal of Functional Analysis 260 (2011), no. 12, 3535–3595, §2.2: Example 2.7 and the paragraph on atoms and molecules after Theorem 2.1; numbers from arXiv:1009.2836v3. <https://doi.org/10.1016/j.jfa.2010.11.017>
- Robert Nyden Hill, *Proof that the $\mathrm H^-$ ion has only one bound state*, Physical Review Letters 38 (1977), no. 12, 643–646. <https://doi.org/10.1103/physrevlett.38.643>
- Phan Thành Nam, *The ionization problem*, EMS Newsletter 118 (December 2020), 22–27, §1, Theorem 1. <https://doi.org/10.4171/news/118/6>
